"""Shows that every position of a book is won: build/prove11 writes a certificate for it and build/check reads every line.

    python3 tools/check_book.py books/11x11/open/centre-2026-12-28.book [--known "books/11x11/open/pool.book"] [--jobs 4] [--python 30]

A book only says where to look (merge_books.py), so no proof depends on this. It is for books that come from a search that
did not end, such as the one on the centre (docs/CENTRE.md): it tells whether the positions in them are really won for
Black. Every position of the book (Black to move) becomes one certificate; the prover may use the book itself and --known.
--python: for so many positions, picked at random, tools/check.py reads the certificate too (all lines, or 200 at random).
"""
import argparse, glob, os, random, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("book"); ap.add_argument("--known", default="books/11x11/open/pool.book"); ap.add_argument("--jobs", type=int, default=os.cpu_count())
ap.add_argument("--python", type=int, default=0); ap.add_argument("--seconds", type=float, default=30); ap.add_argument("--build", default="build")
ap.add_argument("--net", default="net/threat.net"); ap.add_argument("--guide", default="net/guide11.net")
a = ap.parse_args()

head, body = open(a.book, "rb").read().split(b"\ndata\n", 1)
head = dict(l.split(" ", 1) for l in head.decode().splitlines()[1:])
N = int(head["size"]); B = (N * N + 7) // 8; step = 2 * B + 1
assert head["attacker"] == "black" and len(body) == step * int(head["lines"]), "not a book of Black's wins"
keys = [body[i:i + 2 * B] for i in range(0, len(body), step)]
name = lambda c: chr(97 + c % N) + str(c // N + 1)
def moves(k):                                     # the stones of the position, black and white in turn
    bl, wh = int.from_bytes(k[:B], "little"), int.from_bytes(k[B:], "little")
    b, w = [c for c in range(N * N) if bl >> c & 1], [c for c in range(N * N) if wh >> c & 1]
    assert len(b) == len(w), "Black has to be to move"
    return [name(c) for pair in zip(b, w) for c in pair]
known = [x for p in a.known.split() for f in sorted(glob.glob(p)) for x in ("--known", f)] + ["--known", a.book]
random.seed(1); python = set(random.sample(range(len(keys)), min(a.python, len(keys))))
work = tempfile.mkdtemp()

def one(i):
    cert = os.path.join(work, f"{i}.cert")
    subprocess.run([f"{a.build}/prove{N}", "--net", a.net, "--guide", a.guide, "--threads", "1", "--seconds", str(a.seconds), *known, "--cert", cert,
                    *moves(keys[i])], capture_output=True, text=True)
    if not os.path.exists(cert): return i, "no certificate", ""
    out = subprocess.run([f"{a.build}/check", cert, "1"], capture_output=True, text=True).stdout
    if "VERIFIED" not in out: return i, "check: " + out.strip()[-200:], ""
    py = ""
    if i in python:
        p = subprocess.run([sys.executable, "tools/check.py", cert, "--sample", "200", "--jobs", "1"], capture_output=True, text=True)
        py = next((l for l in p.stdout.split("\n") if l.startswith(("OK:", "WRONG:"))), "no verdict")
        if p.returncode or not py.startswith("OK:"): return i, "check.py: " + py, py
    os.remove(cert)
    return i, None, py

t0 = time.time(); bad = 0
with ThreadPoolExecutor(a.jobs) as ex:
    for i, err, py in ex.map(one, range(len(keys))):
        if err: bad += 1; print(f"position {i} ({' '.join(moves(keys[i]))}): {err}", flush=True)
        if py and not err: print(f"position {i}, tools/check.py: {py}", flush=True)
print(f"{len(keys) - bad} of {len(keys)} positions VERIFIED by build/check, {len(python)} of them also by tools/check.py; {time.time() - t0:.0f}s")
sys.exit(bad > 0)
