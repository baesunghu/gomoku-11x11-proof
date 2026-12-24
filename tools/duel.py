"""A strong engine plays White against the proof: Black plays only what the certificates say.

  python tools/finish.py build/f5 --known "books/11x11/f5/*.book" f5            first: writes the certificates build/f5/*.cert
  python tools/duel.py "build/f5/*.cert" --engine DIR [--seconds 1] [--jobs 4] [--out games.txt]

One game for each certificate, that is for each first reply of White. After that the engine (see rapfi.py) chooses White's
moves. Black does not search for good moves: he wins by continuous fours if he can and plays the move of the certificate
otherwise. This proves nothing that the checkers have not proven; it shows the strategy at work against a good defence, and
that the rules of the proof are the rules of a program that was written by other people.
"""
import argparse, glob, os, queue, sys, threading
from functools import lru_cache
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rapfi import Board, Engine

WINDOWS, THROUGH = [], []                           # every five cells in a row as a bit mask, and those through a cell
ones = lambda x: bin(x).count("1")


def prepare(n):
    for r in range(n):
        for c in range(n):
            for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
                if r + 4 * dr < n and 0 <= c + 4 * dc < n: WINDOWS.append(sum(1 << (r + k * dr) * n + c + k * dc for k in range(5)))
    THROUGH.extend([w for w in WINDOWS if w >> c & 1] for c in range(n * n))


def five(s, c): return any(w & ~s == 0 for w in THROUGH[c])            # does side s have five in a row through c?
def completes(s, o):                                                   # cells where side s completes a five
    out = 0
    for w in WINDOWS:
        if not w & o and ones(w & s) == 4: out |= w & ~s
    return out


@lru_cache(maxsize=500_000)
def fours(a, d):                                                       # a to move: the first move of a win by continuous fours, or 0
    if x := completes(a, d): return x & -x
    must = completes(d, a)
    if ones(must) > 1: return 0
    for w in WINDOWS:
        if w & d or ones(w & a) != 3: continue
        e = w & ~a; x = e & -e
        for m, r in ((x, e ^ x), (e ^ x, x)):                          # play m, the other side must answer r
            if (not must or m == must) and (ones(completes(a | m, d)) > 1 or fours(a | m, d | r)): return m
    return 0


class Certificate:                                                     # the format is explained in check.py
    def __init__(self, path):
        with open(path, "rb") as f:
            head = {}
            while (l := f.readline().decode().strip()) != "data": k, _, v = l.partition(" "); head[k] = v
            self.start, self.board, self.raw = head["start"].split(), Board(int(head["size"])), f.read()
        self.size = 2 * self.board.B + 1; self.count = len(self.raw) // self.size
        self.table = {self.raw[i:i + self.size - 1]: self.raw[i + self.size - 1] for i in range(0, len(self.raw), self.size)}
    def look(self, a, d):                                              # Black's move in this position as a bit, or 0
        cells, white = [c for c in range(self.board.NC) if a >> c & 1], [c for c in range(self.board.NC) if d >> c & 1]
        best = min((sum(1 << m[c] for c in cells).to_bytes(self.board.B, "little") + sum(1 << m[c] for c in white).to_bytes(self.board.B, "little"), k)
                   for k, m in enumerate(self.board.SYM))
        m = self.table.get(best[0]); return 0 if m is None else 1 << self.board.INV[best[1]][m]


def follow(cert, a, d, extra, done):
    """Black to move. `extra`: white stones that the certificate does not know about; it goes on as if White had passed.
    Does Black win against every reply if he plays on like that?"""
    if fours(a, d) or (a, d, extra) in done: return True
    m = cert.look(a, d & ~extra)
    if not m or (a | d) & m: return False
    ok = five(a | m, m.bit_length() - 1)
    if not ok:
        for c in range(cert.board.NC):
            s = 1 << c
            if (a | m | d) & s: continue
            if five(d | s, c) or not after(cert, a | m, d, extra, s, done): return False
        ok = True
    done.add((a, d, extra)); return ok


def after(cert, a, d, extra, s, done):                                 # White has played s: the extra stones from now on, as (extra,), or None
    if fours(a, d | s): return (extra,)
    if cert.look(a, (d | s) & ~extra) and (not extra or follow(cert, a, d | s, extra, done)): return (extra,)
    if cert.look(a, d & ~extra) and follow(cert, a, d | s, extra | s, done): return (extra | s,)
    return None


def play(path, engine, seconds):
    cert = Certificate(path); b = cert.board; line = [b.cell(m) for m in cert.start]; a, d = 1 << line[0], 1 << line[1]; extra = 0
    while True:
        m = fours(a, d) or cert.look(a, d & ~extra)
        if not m or (a | d) & m: return line, "NO MOVE FOR BLACK"
        a |= m; line.append(m.bit_length() - 1)
        if five(a, line[-1]): return line, "Black wins"
        if len(line) == b.NC: return line, "THE BOARD IS FULL"
        best = engine.ask(line, seconds, 1)
        if not best: return line, "THE ENGINE HAS NO MOVE"
        s = 1 << best[0][0]
        if (a | d) & s: return line, "THE ENGINE PLAYS ON A STONE"
        if five(d | s, best[0][0]): return line + [best[0][0]], "WHITE WINS"
        x = after(cert, a, d, extra, s, set())
        if x is None: return line + [best[0][0]], "NOT IN THE CERTIFICATE"
        d |= s; extra = x[0]; line.append(best[0][0])


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("certificates"); ap.add_argument("--engine", required=True); ap.add_argument("--seconds", type=float, default=1)
    ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--out"); arg = ap.parse_args()
    files = sorted(glob.glob(arg.certificates), key=lambda f: -os.path.getsize(f)); prepare(11); jobs, games, lock = queue.Queue(), {}, threading.Lock()
    for f in files: jobs.put(f)
    def work():
        engine = Engine(arg.engine, Board(11), 256)
        while True:
            try: f = jobs.get_nowait()
            except queue.Empty: break
            line, end = play(f, engine, arg.seconds); text = " ".join(map(Board(11).name, line))
            with lock: games[f] = (line, end, text); print(f"{len(games):3} {end}, {len(line)} moves: {text}", flush=True)
        engine.close()
    threads = [threading.Thread(target=work) for _ in range(arg.jobs)]
    for t in threads: t.start()
    for t in threads: t.join()
    lengths = sorted(len(l) for l, _, _ in games.values()); won = sum(e == "Black wins" for _, e, _ in games.values())
    print(f"{won} of {len(files)} games won by Black; the shortest took {lengths[0]} moves, the longest {lengths[-1]}, half of them at most {lengths[len(lengths) // 2]}")
    if arg.out:
        with open(arg.out, "w") as f:
            for name in sorted(games, key=lambda n: (games[n][0][1] % 11, games[n][0][1])): f.write(games[name][2] + "\n")
    sys.exit(won != len(files))


if __name__ == "__main__": main()
