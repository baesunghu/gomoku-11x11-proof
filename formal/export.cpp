// Turns a certificate into the list of the attacker's moves that the formally verified checker (Checker.v) reads.
//
//   export <file.cert> <out.moves> [moves...]
//
// The moves name a position inside the certificate; without them it is the position that the certificate is about.
//
// The checker walks through the game in a fixed order: White's replies cell by cell, replies that lose to continuous
// fours and positions it has already seen are skipped, for every other position it needs one move of Black. This
// program walks in exactly the same order and writes these moves, one byte each. Nothing here has to be trusted:
// with a wrong move in the list the checker refuses. If White is the attacker, the colours are exchanged: the checker
// calls the attacker Black. If the defender is to move, <out>.left_out gets the replies that the certificate leaves out.
// <out>.stones gets the number of stones that the attacker needs at most from here on; the checker makes sure of it, too.
#define main check_main
#include "../src/check.cpp"
#undef main

typedef uint64_t u64;
struct Win { u64 w0, w1; };                                  // a row of five as two words, split as in Bits.v
typedef std::vector<Win> List;
typedef std::vector<uint8_t> Line;
static const int SPLIT = 63, BUDGET = 200, KEEP = 3;         // numbers of Checker.v
static List wins; static std::vector<List> through;

static u64 mask0(int c) { return c < SPLIT ? 1ull << c : 0; }
static u64 mask1(int c) { return c < SPLIT ? 0 : 1ull << (c - SPLIT); }
static int one(u64 y0, u64 y1) {                             // the only cell of the set, 255 if it has none or several
    if (y1 == 0) return y0 && !(y0 & (y0 - 1)) ? __builtin_ctzll(y0) : 255;
    return y0 == 0 && !(y1 & (y1 - 1)) ? __builtin_ctzll(y1) + SPLIT : 255;
}
static bool two(u64 y0, u64 y1, int& x, int& h) {            // exactly two cells
    if (__builtin_popcountll(y0) + __builtin_popcountll(y1) != 2) return false;
    x = y0 ? __builtin_ctzll(y0) : __builtin_ctzll(y1) + SPLIT;
    h = y1 ? 63 - __builtin_clzll(y1) + SPLIT : 63 - __builtin_clzll(y0);
    if (!y0) return true;                                    // both in the second word: smaller cell first as well
    return true;
}
static bool blocked(const Win& w, u64 d0, u64 d1) { return (w.w0 & d0) | (w.w1 & d1); }
// where the side with stones s completes five next, among the rows through c: 255 nowhere, 254 in several cells
static int holes(int c, u64 s0, u64 s1, u64 o0, u64 o1) {
    int must = 255;
    for (auto& w : through[(size_t)c]) if (!blocked(w, o0, o1)) {
        int h = one(w.w0 & ~s0, w.w1 & ~s1);
        if (h == 255) continue;
        if (must == 255) must = h; else if (must != h) return 254;
    }
    return must;
}
static int used = 0;                                         // black stones for the line that was replayed last, the five included
static bool replay(const Line& line, size_t i, u64 a0, u64 a1, u64 d0, u64 d1, int must) {
    if (i == line.size()) return false;
    const int x = line[i];
    if (((a0 | d0) & mask0(x)) || ((a1 | d1) & mask1(x)) || (must != 255 && must != x)) return false;
    const u64 b0 = a0 | mask0(x), b1 = a1 | mask1(x);
    const int h = holes(x, b0, b1, d0, d1);
    if (h >= 254) { used = (int)i + 2; return h == 254; }
    const u64 e0 = d0 | mask0(h), e1 = d1 | mask1(h);
    const int mu = holes(h, e0, e1, b0, b1);
    return mu != 254 && replay(line, i + 1, b0, b1, e0, e1, mu);
}
struct Plan { int x, h; List fresh; };
static bool find(int depth, int& n, u64 a0, u64 a1, u64 d0, u64 d1, int must, const List& l, Line& line) {
    if (depth == 0 || n == 0) return false;
    n--;
    std::vector<Plan> plans;
    for (auto& w : l) if (!blocked(w, d0, d1)) {
        int x, h;
        if (!two(w.w0 & ~a0, w.w1 & ~a1, x, h)) continue;
        for (int k = 0; k < 2; k++, std::swap(x, h)) {
            if (must != 255 && must != x) continue;
            const u64 b0 = a0 | mask0(x), b1 = a1 | mask1(x);
            Plan p{x, h, {}};
            for (auto& v : through[(size_t)x]) if (!blocked(v, d0, d1)) {
                const u64 y0 = v.w0 & ~b0, y1 = v.w1 & ~b1;
                const int z = one(y0, y1); int s, t;
                if (z != 255) { if (z != h) { line.push_back((uint8_t)x); return true; } }
                else if (two(y0, y1, s, t)) p.fresh.push_back(v);
            }
            plans.push_back(std::move(p));
        }
    }
    for (auto& p : plans) {
        const u64 b0 = a0 | mask0(p.x), b1 = a1 | mask1(p.x), e0 = d0 | mask0(p.h), e1 = d1 | mask1(p.h);
        const int mu = holes(p.h, e0, e1, b0, b1);
        if (mu == 254) continue;
        p.fresh.insert(p.fresh.end(), l.begin(), l.end());
        line.push_back((uint8_t)p.x);
        if (find(depth - 1, n, b0, b1, e0, e1, mu, p.fresh, line)) return true;
        line.pop_back();
    }
    return false;
}

struct Exporter {
    Board b;                                                 // the same position for the certificate's strategy
    struct Won { int longest; uint8_t move, reply; int line; };
    std::unordered_map<std::string, Won> won;                // position -> black stones that are enough, black's move, the reply that
    std::vector<Line> series;                                // costs him the most, and the series of fours against it (-1: none)
    int reply = 0, line = -1;                                // the reply and the series for the last call of answers
    int longest = 0;                                         // the same for the last call of answers or visit
    std::vector<uint8_t> moves;
    static std::string key(u64 a0, u64 a1, u64 d0, u64 d1) { const u64 k[4] = {a0, a1, d0, d1}; return std::string((const char*)k, sizeof k); }
    int foursMove() {                                        // first move of a win by continuous fours
        int five = -1;
        b.windowsWith(4, [&](size_t w) { five = b.hole(w); return false; });
        if (five >= 0) return five;
        for (size_t w = 0; w < b.code.size(); w++) if (b.code[w] == 3) for (int a : windowCells[w]) if (b.at[(size_t)a] < 0) {
            int must = -1; bool no = false;
            b.windowsWith(24, [&](size_t v) { int c = b.hole(v); no |= must >= 0 && must != c; must = c; return true; });
            if (no || (must >= 0 && must != a)) continue;
            int d = -1; for (int c : windowCells[w]) if (b.at[(size_t)c] < 0 && c != a) d = c;
            b.put(a, 0);
            bool ok = false; b.windowsWith(4, [&](size_t v) { ok |= b.hole(v) != d; return true; });
            b.put(d, 1); ok = ok || b.fours(); b.del(d, 1); b.del(a, 0);
            if (ok) return a;
        }
        return -1;
    }
    bool stop(const char* why) { std::printf("cannot export: %s\n", why); return false; }
    // White to move in (b, d), which is on the board: every reply but those in `skip`, cell by cell; four: the only reply to a four
    bool answers(u64 b0, u64 b1, u64 d0, u64 d1, int four, std::vector<int> extra, const std::vector<int>& skip = {}) {
        List l; for (auto& w : wins) { int x, h; if (!blocked(w, d0, d1) && two(w.w0 & ~b0, w.w1 & ~b1, x, h)) l.push_back(w); }
        bool some = false; std::vector<Line> lines; int most = 0, by = 0, with = -1;
        auto count = [&](int n, int c, const Line* s) { if (n > most) { most = n; by = c; with = s ? (int)series.size() : -1; if (s) series.push_back(*s); } };
        for (int c = 0; c < NC; c++) {
            if (b.at[(size_t)c] >= 0 || (four != 255 && c != four) || std::find(skip.begin(), skip.end(), c) != skip.end()) continue;
            some = true;
            const u64 e0 = d0 | mask0(c), e1 = d1 | mask1(c);
            if (auto it = won.find(key(b0, b1, e0, e1)); it != won.end()) { count(it->second.longest, c, nullptr); continue; }
            const int mu = holes(c, e0, e1, b0, b1);
            if (mu == 254) return stop("White gets two fours");
            size_t i = 0;
            while (i < lines.size() && !replay(lines[i], 0, b0, b1, e0, e1, mu)) i++;
            if (i < lines.size()) { count(used, c, &lines[i]); std::rotate(lines.begin(), lines.begin() + (long)i, lines.begin() + (long)i + 1); continue; }
            Line line; int n = BUDGET;
            if (find(40, n, b0, b1, e0, e1, mu, l, line) && replay(line, 0, b0, b1, e0, e1, mu)) {
                count(used, c, &line); lines.insert(lines.begin(), line); if ((int)lines.size() > KEEP) lines.pop_back();
                continue;
            }
            b.put(c, 1);
            std::vector<int> x = extra;
            if (!(b.lookup(extra) >= 0 && (extra.empty() || b.follow(extra)))) {
                extra.push_back(c);                          // the certificate answers as if White had passed
                if (b.lookup(extra) >= 0) x = extra;
                extra.pop_back();
            }
            const bool ok = visit(b0, b1, e0, e1, mu, x);
            b.del(c, 1);
            if (!ok) return false;
            count(longest, c, nullptr);
        }
        longest = most; reply = by; line = with;
        return some || stop("the board is full");
    }
    bool visit(u64 a0, u64 a1, u64 d0, u64 d1, int must, std::vector<int> extra) {
        int m = b.lookup(extra);
        if (m >= 0 && b.at[(size_t)m] >= 0) m = -1;
        if (!extra.empty() || m < 0) { int q = foursMove(); if (q >= 0) m = q; }
        if (m < 0) return stop("the certificate has no move");
        moves.push_back((uint8_t)m);
        if (must != 255 && must != m) return stop("a four of White is not stopped");
        const u64 b0 = a0 | mask0(m), b1 = a1 | mask1(m);
        int four = 255; bool five = false;
        for (auto& w : through[(size_t)m]) if (!blocked(w, d0, d1)) five |= !((w.w0 & ~b0) | (w.w1 & ~b1));
        four = holes(m, b0, b1, d0, d1);
        longest = reply = 0; line = -1;
        if (!five && four == 254) longest = 1;
        if (!five && four != 254) {
            b.put(m, 0);
            const bool ok = answers(b0, b1, d0, d1, four, extra);
            b.del(m, 0);
            if (!ok) return false;
        }
        ++longest; won[key(a0, a1, d0, d1)] = {longest, (uint8_t)m, (uint8_t)reply, line};
        return true;
    }
};

#ifndef NO_EXPORT                                            // count.cpp uses the functions above
int main(int argc, char** argv) {
    if (argc < 3) { std::printf("export <file.cert> <out.moves> [moves...]\n"); return 2; }
    std::ifstream in(argv[1], std::ios::binary);
    std::string line, start, except, attacker; int size = 0; size_t count = 0;
    std::getline(in, line);
    while (std::getline(in, line) && line != "data") {
        std::istringstream s(line); std::string k; s >> k;
        if (k == "size") s >> size; else if (k == "start") std::getline(s, start); else if (k == "except") std::getline(s >> std::ws, except); else if (k == "attacker") s >> attacker; else if (k == "lines") s >> count;
    }
    if (size != 11) { std::printf("the formal checker is written for 11x11\n"); return 2; }
    if (argc > 3) { start = except = ""; for (int i = 3; i < argc; i++) start += std::string(i > 3 ? " " : "") + argv[i]; }
    geometry(size);
    for (size_t i = 0; i < count; i++) { std::string p((size_t)(2 * BYTES), 0); uint8_t m; in.read(p.data(), 2 * BYTES); in.read((char*)&m, 1); table[p] = m; }
    Rng rng{0x2545F4914F6CDD1Dull};
    for (auto& v : stoneKey) for (int c = 0; c < NC; c++) { uint64_t a = rng.next(), b = rng.next(); v.push_back({a, b}); }
    through.resize((size_t)NC);
    for (auto& cells : windowCells) {
        Win w{0, 0}; for (int c : cells) { w.w0 |= mask0(c); w.w1 |= mask1(c); }
        wins.push_back(w); for (int c : cells) through[(size_t)c].push_back(w);
    }
    Exporter e; std::istringstream s(start); std::string mv; u64 a[2]{}, d[2]{};
    auto number = [](const std::string& m) { return (std::atoi(m.c_str() + 1) - 1) * N + m[0] - 'a'; };
    const int white = attacker == "white"; int n = 0; std::vector<int> skip;
    for (; s >> mv; n++) { const int c = number(mv), side = (n & 1) ^ white; e.b.put(c, side); (side ? d : a)[0] |= mask0(c); (side ? d : a)[1] |= mask1(c); }
    for (std::istringstream x(except); x >> mv; ) skip.push_back(number(mv));
    const bool defToMove = (n & 1) ^ white;
    if (!(defToMove ? e.answers(a[0], a[1], d[0], d[1], 255, {}, skip) : e.visit(a[0], a[1], d[0], d[1], 255, {}))) return 1;
    std::ofstream(argv[2], std::ios::binary).write((const char*)e.moves.data(), (std::streamsize)e.moves.size());
    std::string f = argv[2]; f = f.substr(0, f.rfind('.')); std::ofstream(f + ".stones") << e.longest << "\n";
    if (defToMove) std::ofstream(f + ".left_out") << except << "\n";
    std::printf("%s%s: %zu lines -> %zu moves, at most %d more stones\n", start.c_str(), except.empty() ? "" : (" (without the replies " + except + ")").c_str(), count, e.moves.size(), e.longest);
    // the longest game: the defender always gives the reply that costs the attacker the most stones
    std::string game = start;
    auto put = [&](int c, u64* side) { game += std::string(" ") + (char)('a' + c % N) + std::to_string(c / N + 1); side[0] |= mask0(c); side[1] |= mask1(c); };
    auto finish = [&](int x) {                               // two fours at once: the defender stops one, the attacker completes the other
        std::vector<int> ends;
        for (auto& w : through[(size_t)x]) if (int z; !blocked(w, d[0], d[1]) && (z = one(w.w0 & ~a[0], w.w1 & ~a[1])) != 255 && std::find(ends.begin(), ends.end(), z) == ends.end()) ends.push_back(z);
        put(ends.at(0), d); put(ends.at(1), a);
    };
    auto defend = [&](int r, int s) {                        // false: a series of fours has ended the game
        put(r, d);
        if (s < 0) return true;
        for (int x : e.series[(size_t)s]) { put(x, a); const int h = holes(x, a[0], a[1], d[0], d[1]); if (h == 254) { finish(x); break; } put(h, d); }
        return false;
    };
    for (bool on = !defToMove || defend(e.reply, e.line); on; ) {
        const auto w = e.won.at(Exporter::key(a[0], a[1], d[0], d[1])); put(w.move, a);
        bool five = false; for (auto& v : through[(size_t)w.move]) five |= !((v.w0 & ~a[0]) | (v.w1 & ~a[1]));
        if (five) break;
        if (holes(w.move, a[0], a[1], d[0], d[1]) == 254) { finish(w.move); break; }
        on = defend(w.reply, w.line);
    }
    std::printf("the longest game:%s\n", game.c_str());
}
#endif
