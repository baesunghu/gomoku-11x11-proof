"""Checks the lists with the other way in which Coq can compute.

    python3 native.py f5-a1 [f5-a2 ...]                  only these lists
    python3 native.py                                    all 65 lists of 1.f5, then the theorem (Main.v)
    JOBS=4 COQC=/path/to/coqc python3 native.py          number of parallel runs (default 2), which Coq

Everywhere else in this folder Coq computes with vm_compute, an interpreter for bytecode. native_compute translates the
checker into OCaml and lets the OCaml compiler turn it into machine code. The two have little in common, so a mistake in one
of them would hardly give the same answer in the other.

It needs a Coq in which native_compute is switched on; the package of Ubuntu is built without it. Take the docker image
coqorg/coq:8.20.1-native or rocq/rocq-prover:9.3.1-native, or opam (opam install coq coq-native), or build Coq from its
sources (./configure -native-compiler ondemand).

All files made here are in build/native. They differ from those of verify.sh in two ways: they say native_cast_no_check
instead of vm_cast_no_check, and the list of moves is put together from arrays of 1000 numbers, because one array of 233,024
numbers is too much for the OCaml compiler. The theorem about each reply is the same. Nothing here has to be trusted: if the
list were cut in the wrong way, Coq would refuse it.
"""
import os, re, resource, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

SIZE, DIR = 1000, "build/native"
os.chdir(os.path.dirname(os.path.abspath(__file__)))
coqc = (os.environ.get("COQC") or ("coqc" if shutil.which("coqc") else "rocq c")).split()
jobs, names = int(os.environ.get("JOBS", "2")), sys.argv[1:]
if "NATIVE_COMPILER_DEFAULT=no" in subprocess.run(coqc + ["-config"], capture_output=True, text=True).stdout:
    sys.exit(f"native_compute is switched off in this Coq ({' '.join(coqc)})")
print(subprocess.run(coqc + ["--version"], capture_output=True, text=True).stdout.strip(), flush=True)
hard = resource.getrlimit(resource.RLIMIT_STACK)[1]; resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))      # for the OCaml compiler

def coq(file):
    r = subprocess.run(coqc + ["-q", "-w", "-deprecated", "-R", ".", "", file], cwd=DIR, capture_output=True, text=True); text = r.stdout + r.stderr
    if r.returncode or "Warning" in text: sys.exit(f"{file}: FAILED\n{text}")          # a warning could mean that vm_compute was used
    return text

def pieces(text):
    head, rest = text.split("[|"); numbers = rest[:rest.rindex("| 0 |]")].split(";"); cut = [numbers[i:i + SIZE] for i in range(0, len(numbers), SIZE)]
    return head[:head.index("Definition")] + "".join(f"Definition c{i} : array int := [|{';'.join(c)} | 0 |].\n" for i, c in enumerate(cut)) + f"""
From Coq Require Import List.
Import ListNotations.
Fixpoint copy (k : nat) (from to : array int) (i j : int) : array int :=
  match k with O => to | S k => copy k from (to.[j <- from.[i]]) (i + 1) (j + 1) end.
Fixpoint join (l : list (array int)) (to : array int) (j : int) : array int :=
  match l with [] => to | c :: l => join l (copy {SIZE} c to 0 j) (j + {SIZE}) end.
Definition moves : array int := join [{'; '.join(f'c{i}' for i in range(len(cut)))}] (PArray.make {SIZE * len(cut)} 0) 0.
"""

def check(name):
    t = time.time(); f = name.replace("-", "_"); subprocess.run([sys.executable, "moves.py", "unpack", name], cwd=DIR, check=True)
    for file, change in ((f"build/Moves_{f}.v", pieces), (f"build/Won_{f}.v", lambda s: s.replace("vm_cast_no_check", "native_cast_no_check"))):
        text = change(open(f"{DIR}/{file}").read()); open(f"{DIR}/{file}", "w").write(text); coq(file)
    assert "native_cast_no_check" in text; print(f"{name}: accepted with native_compute in {time.time() - t:.0f} s", flush=True)

os.makedirs(DIR, exist_ok=True); shutil.copytree("moves", DIR + "/moves", dirs_exist_ok=True); shutil.copy("moves.py", DIR)
for f in ("Game", "Value", "Bits", "Symmetry", "Checker", "Position", "Main"): shutil.copy(f + ".v", DIR)
for f in ("Game", "Value", "Bits", "Symmetry", "Checker", "Position"): coq(f + ".v")
everything = sorted((f[:-3] for f in os.listdir("moves") if f.startswith("f5-")), key=lambda n: -os.path.getsize(f"moves/{n}.xz"))
with ThreadPoolExecutor(jobs) as pool: done = [pool.submit(check, n) for n in names or everything]; [d.result() for d in done]
if not names:
    text = coq("Main.v"); print(text)
    others = [l for l in re.findall(r"^[A-Za-z].*", text, re.M) if not re.match(r"Axioms:|(PrimInt63|Uint63|PArray|Uint63Axioms|PrimArray|ArrayAxioms)\.", l)]
    if others: sys.exit("UNEXPECTED ASSUMPTIONS:\n" + "\n".join(others))
    print("Main.v: accepted, and every list has been computed with native_compute.")
