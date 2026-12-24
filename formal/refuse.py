"""Does Coq refuse wrong lists? Spoils a correct list in six ways and lets Coq check each copy.

    ./verify.sh f5-a1                       first the correct list (this also compiles the files that all lists need)
    python3 refuse.py f5-a1 [jobs]          then the wrong ones, about three minutes each for f5-a1

The six ways: one move changed in the first, a middle or the last tenth of the list; one move left out; the last 1000 moves
left out; the correct list with the claim that one stone less is enough. The changes are the same in every run.
All six must be refused. (If you try other lists: a changed move may happen to win as well, and then Coq is right to accept.)
"""
import lzma, os, random, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

os.chdir(os.path.dirname(os.path.abspath(__file__)))
name = sys.argv[1] if len(sys.argv) > 1 else "f5-a1"; jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
good = lzma.decompress(open(f"moves/{name}.xz", "rb").read()); size, rng = len(good), random.Random(5)
stones = {n: int(k) for n, k in (l.split(":") for l in open("moves/stones.txt"))}.get(name, 61)
coqc = ["coqc"] if shutil.which("coqc") else ["rocq", "c"]

def spoiled():
    for part, start in (("first", 0), ("middle", size // 2), ("last", size - size // 10)):
        data = bytearray(good); i = start + rng.randrange(size // 10); data[i] = (data[i] + 1 + rng.randrange(119)) % 121
        yield part, f"move {i} of {size} changed", bytes(data), stones
    i = rng.randrange(size); yield "gap", f"move {i} of {size} left out", good[:i] + good[i + 1:], stones
    yield "cut", f"the last 1000 of {size} moves left out", good[:-1000], stones
    yield "stones", f"the correct list, but {stones - 1} stones instead of {stones}", good, stones - 1

def run(case):
    kind, what, data, limit = case; d = f"build/refuse/{kind}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/in"); t = time.time()
    for f in ("Game", "Value", "Bits", "Checker", "Position"): shutil.copy(f + ".vo", d)
    shutil.copy("moves.py", d); open(f"{d}/in/{name}.moves", "wb").write(data); open(f"{d}/in/{name}.stones", "w").write(str(limit))
    for step in (["pack", "in"], ["unpack", name]): subprocess.run([sys.executable, "moves.py"] + step, cwd=d, check=True, stdout=subprocess.DEVNULL)
    f = name.replace("-", "_"); r = None
    for v in ("Moves", "Won"): r = subprocess.run(coqc + ["-q", "-w", "-deprecated", "-R", ".", "", f"build/{v}_{f}.v"], cwd=d, capture_output=True, text=True)
    text = " ".join((r.stdout + r.stderr).split()); refused = r.returncode != 0 and "true = true" in text and "accepts" in text
    print(f"{what}: {'refused' if refused else 'ACCEPTED' if r.returncode == 0 else 'another error: ' + text[:300]} after {time.time() - t:.0f} s", flush=True)
    return refused

with ThreadPoolExecutor(jobs) as pool: results = list(pool.map(run, spoiled()))
print(f"{sum(results)} of {len(results)} wrong lists refused"); sys.exit(not all(results))
