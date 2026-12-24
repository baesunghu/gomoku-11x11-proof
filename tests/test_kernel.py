"""Is Coq's fast way of computing right? The lists are checked with a virtual machine (vm_compute). Here the plain kernel of Coq,
which goes step by step and needs no such machine, has to come to the same answers. It is about 50 times slower.

    ./build.sh && g++ -std=c++20 -O3 -march=native -o build/export formal/export.cpp -pthread
    python3 tests/test_kernel.py [a1 b2 ...]      one small position out of the list of each reply to 1.f5 (all 65 replies)
    python3 tests/test_kernel.py --whole a10      the whole list of one reply (a10 is the shortest and takes some hours)

For each small position Coq is asked three times whether its checker accepts a list of moves: the right list, the same with one
stone less than Black needs, and a list with one wrong move. The virtual machine says yes or no, and then the kernel has to
prove that this is the answer. JOBS: number of parallel runs; COQC: which Coq. The files are in build/kernel.
"""
import os, random, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DIR, N = "build/kernel", 11
coqc = (os.environ.get("COQC") or ("coqc" if shutil.which("coqc") else "rocq c")).split()
replies = [chr(97 + q) + str(r + 1) for q in range(N // 2 + 1) for r in range(N) if (r, q) != (4, 5)]
cell = lambda m: N * (int(m[1:]) - 1) + ord(m[0]) - 97
name = lambda c: chr(97 + c % N) + str(c // N + 1)

def coq(file, text=None):
    if text is not None: open(f"{DIR}/{file}.v", "w").write(text)
    r = subprocess.run(coqc + ["-q", "-w", "-deprecated", "-R", ".", "", file + ".v"], cwd=DIR, capture_output=True, text=True)
    return r.returncode == 0, r.stdout + r.stderr

def export(reply, line, seen):
    """the list of Black's moves from this position on and the number of stones he needs, from the certificate of the reply"""
    key = " ".join(line)
    if key not in seen:
        out = f"{DIR}/{reply}.moves"; r = subprocess.run(["build/export", f"{DIR}/{reply}.cert", out, *line], capture_output=True, text=True)
        m = re.search(r"-> \d+ moves, at most (\d+) more", r.stdout); seen[key] = (open(out, "rb").read(), int(m[1])) if r.returncode == 0 and m else None
    return seen[key]

def has_four(white, black):                       # White threatens to make five: the checker takes no such position to start with
    for c in range(N * N):
        for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
            row = [(c // N + i * dr, c % N + i * dc) for i in range(5)]
            if all(0 <= a < N and 0 <= b < N for a, b in row):
                cells = {N * a + b for a, b in row}
                if len(cells & white) == 4 and not cells & black: return True
    return False

def small(reply, rng):
    """follows the certificate against random replies of White until Black needs between 25 and 120 moves in the list"""
    cert, seen = f"{DIR}/{reply}.cert", {}
    if not os.path.exists(cert):
        subprocess.run(["build/prove11", "--guide", "net/guide11.net", "--known", f"books/11x11/f5/f5-{reply}.book", "--cert", cert, "f5", reply], check=True, capture_output=True)
    while True:
        line = ["f5", reply]; x = export(reply, line, seen)
        while x and len(x[0]) > 120:
            m = name(x[0][0]); black, white = {cell(a) for a in line[0::2]} | {cell(m)}, {cell(a) for a in line[1::2]}
            w = rng.choice([c for c in range(N * N) if c not in black and c not in white])
            if has_four(white | {w}, black): break
            line = line + [m, name(w)]; x = export(reply, line, seen)
        if x and 25 <= len(x[0]) <= 120: return line, *x

def words(data): return "[|" + "; ".join(str(sum(x << 7 * j for j, x in enumerate(data[i:i + 8]))) for i in range(0, len(data), 8)) + " | 0 |]"

def test(reply):
    rng = random.Random(reply); line, good, n = small(reply, rng); bad = bytearray(good); i = rng.randrange(len(good)); taken = {cell(a) for a in line}
    bad[i] = rng.choice([c for c in range(N * N) if c not in taken and c != good[i]])
    black, white = ("[" + "; ".join(str(cell(m)) for m in side) + "]" for side in (line[0::2], line[1::2]))
    text = f"""From Coq Require Import Uint63 PArray.
Open Scope uint63_scope. Open Scope array_scope.
Definition good : array int := {words(good)}.
Definition bad : array int := {words(bytes(bad))}.
From Coq Require Import ZArith List.
Require Import Game Value Bits Position.
Import ListNotations. Open Scope uint63_scope.
"""
    asked = [f"accepts {moves} {k} {black} {white}" for moves, k in (("good", n), ("good", n - 1), ("bad", n))]
    ok, out = coq(f"Machine_{reply}", text + "".join(f"Eval vm_compute in {a}.\n" for a in asked)); said = re.findall(r"= (true|false)", out); t = time.time()
    if not ok or len(said) != 3 or said[0] != "true": return False, f"{reply}: {out[-500:]}"
    ok, out = coq(f"Kernel_{reply}", text + "".join(f"Lemma answer{i} : {a} = {s}.\nProof. exact_no_check (eq_refl {s}). Qed.\n" for i, (a, s) in enumerate(zip(asked, said))))
    return ok, f"{' '.join(line)}: {len(good)} moves; virtual machine: {' '.join(said)}; plain kernel: " + (f"the same ({time.time() - t:.0f} s)" if ok else "DIFFERENT " + out[-500:])

def whole(reply):
    f = f"f5_{reply}"; t = time.time(); shutil.copytree("formal/moves", DIR + "/moves", dirs_exist_ok=True); shutil.copy("formal/moves.py", DIR)
    subprocess.run([sys.executable, "moves.py", "unpack", f"f5-{reply}"], cwd=DIR, check=True); text = open(f"{DIR}/build/Won_{f}.v").read(); assert text.count("vm_cast_no_check") == 1
    ok, out = coq(f"build/Moves_{f}"); assert ok, out
    ok, out = coq(f"build/Kernel_{f}", text.replace("vm_cast_no_check", "exact_no_check"))
    return ok, f"f5 {reply}, the whole list: " + (f"accepted by the plain kernel ({time.time() - t:.0f} s)" if ok else "REFUSED " + out[-500:])

os.makedirs(DIR, exist_ok=True); args = sys.argv[1:]; job = test
if args[:1] == ["--whole"]: job, args = whole, args[1:]
for f in ("Game", "Value", "Bits", "Symmetry", "Checker", "Position"):
    shutil.copy(f"formal/{f}.v", DIR); ok, out = coq(f); assert ok, out
good = 0
with ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
    for ok, text in pool.map(job, args or replies): good += ok; print(text, flush=True)
print(f"{good} of {len(args or replies)} the same"); sys.exit(good < len(args or replies))
