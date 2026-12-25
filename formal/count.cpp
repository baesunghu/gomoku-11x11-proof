// Counts what the checker of Checker.v has to do for a list of moves: how many replies of White it looks at, and why each of
// them loses.
//
//   g++ -std=c++20 -O2 -march=native -o build/count formal/count.cpp -pthread
//   xz -dc formal/moves/f5-a1.xz | build/count a1 24          the reply to 1.f5 and its number in moves/stones.txt
//
// It goes through the list in the same order as Checker.v and refuses what that one refuses, but nothing about it is proven.
//
//   doubles   Black makes two fours at once             again     one of the last three series of fours still works
//   forced    White has to stop a four                  found     a new series of fours has been found
//   open      all empty cells are tried                 deeper    Black needs the next move of the list
//   known     the position has been won before          deepest   the longest chain of moves from the list
#define NO_EXPORT
#include "export.cpp"

struct Seen { u64 a0, a1, d0, d1; bool operator==(const Seen& o) const { return a0 == o.a0 && a1 == o.a1 && d0 == o.d0 && d1 == o.d1; } };
struct SeenHash { size_t operator()(const Seen& s) const { return ((((s.a0 * 5871781006564002453ull + s.a1) * 7046029254386353131ull + s.d0) * 4354685564936845355ull + s.d1) * 6385214778229236797ull) >> 20; } };
struct Counter {
    std::vector<uint8_t> list; size_t next = 0;
    std::unordered_map<Seen, std::vector<int>, SeenHash> won;
    long doubles = 0, forced = 0, open = 0, replies = 0, known = 0, again = 0, found = 0, deeper = 0; int deepest = 0, depth = 0; size_t largest = 0;
    bool stop(const char* w) { std::printf("refused: %s at move %zu\n", w, next); return false; }
    void add(int n, u64 a0, u64 a1, u64 d0, u64 d1) { auto& v = won[{a0, a1, d0, d1}]; v.push_back(n); largest = std::max(largest, won.size()); }
    bool reply(int n, u64 b0, u64 b1, u64 d0, u64 d1, int c, const List& l, std::vector<Line>& lines) {
        const u64 e0 = d0 | mask0(c), e1 = d1 | mask1(c); replies++;
        if (auto it = won.find({b0, b1, e0, e1}); it != won.end()) for (int k : it->second) if (k <= n) { known++; return true; }
        const int mu = holes(c, e0, e1, b0, b1);
        if (mu == 254) return stop("two fours of White");
        for (size_t i = 0; i < lines.size(); i++) if (replay(lines[i], 0, b0, b1, e0, e1, mu) && used <= n) { again++; std::rotate(lines.begin(), lines.begin() + (long)i, lines.begin() + (long)i + 1); return true; }
        Line line; int budget = BUDGET;
        if (find(40, budget, b0, b1, e0, e1, mu, l, line) && replay(line, 0, b0, b1, e0, e1, mu) && used <= n) { found++; lines.insert(lines.begin(), line); if ((int)lines.size() > KEEP) lines.pop_back(); return true; }
        deeper++; return visit(n, b0, b1, e0, e1, mu);
    }
    bool visit(int n, u64 a0, u64 a1, u64 d0, u64 d1, int must) {
        if (next >= list.size()) return stop("the list is too short");
        const int m = list[next++];
        if (n < 2 || m >= NC || ((a0 | d0) & mask0(m)) || ((a1 | d1) & mask1(m)) || (must != 255 && must != m)) return stop("a wrong move");
        deepest = std::max(deepest, ++depth);
        const u64 b0 = a0 | mask0(m), b1 = a1 | mask1(m); const int h = holes(m, b0, b1, d0, d1); bool ok = true;
        if (h == 254) doubles++;
        else {
            List l; for (auto& w : wins) { int x, y; if (!blocked(w, d0, d1) && two(w.w0 & ~b0, w.w1 & ~b1, x, y)) l.push_back(w); }
            std::vector<Line> lines;
            if (h != 255) { forced++; ok = reply(n - 1, b0, b1, d0, d1, h, l, lines); }
            else { open++; bool some = false; for (int c = 0; ok && c < NC; c++) if (!((b0 | d0) & mask0(c)) && !((b1 | d1) & mask1(c))) { some = true; ok = reply(n - 1, b0, b1, d0, d1, c, l, lines); } ok = ok && (some || stop("a full board")); }
        }
        depth--; if (ok) add(n, a0, a1, d0, d1); return ok;
    }
};
int main(int argc, char** argv) {                            // count <reply> <stones> < list
    if (argc < 3) return 2;
    geometry(11); through.resize((size_t)NC);
    for (auto& cells : windowCells) { Win w{0, 0}; for (int c : cells) { w.w0 |= mask0(c); w.w1 |= mask1(c); } wins.push_back(w); for (int c : cells) through[(size_t)c].push_back(w); }
    Counter k; for (int c; (c = std::getchar()) != EOF; ) k.list.push_back((uint8_t)c);
    const std::string m = argv[1]; const int r = (std::atoi(m.c_str() + 1) - 1) * N + m[0] - 'a', f5 = 4 * N + 5;
    const bool ok = k.visit(std::atoi(argv[2]), mask0(f5), mask1(f5), mask0(r), mask1(r), 255) && k.next == k.list.size();
    std::printf("%s %s moves %zu doubles %ld forced %ld open %ld replies %ld known %ld again %ld found %ld deeper %ld deepest %d positions %zu\n", m.c_str(), ok ? "accepted" : "REFUSED", k.next, k.doubles, k.forced, k.open, k.replies, k.known, k.again, k.found, k.deeper, k.deepest, k.largest);
    return !ok;
}
