"""A second look at the compiled files by the separate checker that comes with Coq: coqchk, new name rocqchk.

    ./verify.sh                            first, or ./verify.sh f5-a1
    python3 recheck.py [f5-a1 ...]         then this; without a name every list that has been compiled, and the theorem
    JOBS=8 python3 recheck.py              number of parallel runs (default: number of cores)

The checker is much smaller than Coq, it has no tactics and no notations. It opens the compiled files (*.vo), checks every
proof in them again and computes every list again; each list takes it as long as Coq itself. The files that all lists need are
checked together with everything they use from the library of Coq.

At the end it names all assumptions. There must be only the primitive integers and arrays of Coq. Where the library is taken
as already checked (option -norec), the checker cannot see the proofs that two of its modules hide behind a signature, and
names what they prove as well: Under_rel and PrivateImplementsBitwiseSpec. The first run, with the library, shows that they
are proven. One thing this does not test is the compiler for bytecode: the checker runs the bytecode that is in the files.
"""
import glob, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

os.chdir(os.path.dirname(os.path.abspath(__file__)))
chk = "rocqchk" if shutil.which("rocqchk") else "coqchk"
lists = [n.replace("-", "_") for n in sys.argv[1:]] or [f[len("build/Won_"):-3] for f in sorted(glob.glob("build/Won_f5_*.vo"), key=lambda f: -os.path.getsize(f.replace("Won", "Moves")))]
PRIMITIVE = r"\.(PArray|PrimInt63|PrimArray|Uint63|Uint63Axioms|ArrayAxioms)\."
HIDDEN = r"\.(Under_rel|PrivateImplementsBitwiseSpec)\."

def check(what, modules, library=False):
    t = time.time(); args = [w for m in modules for w in ([m] if library else ["-norec", m])]
    r = subprocess.run([chk, "-o", "-bytecode-compiler", "yes", "-R", ".", ""] + args, capture_output=True, text=True); text = r.stdout + r.stderr
    part = {h: b.split("\n") for h, b in re.findall(r"^\* ([^:\n]+):(.*?)(?=^\* |\Z)", text, re.M | re.S)}
    axioms = [l.strip() for l in part.get("Axioms", []) if l.startswith("    ")]; other = [a for a in axioms if not re.search(PRIMITIVE if library else PRIMITIVE + "|" + HIDDEN, a)]
    unsafe = [h for h, b in part.items() if re.search("type-in-type|unsafe|positivity", h) and b[0].strip() != "<none>"]
    if r.returncode or "Modules were successfully checked" not in text or not axioms or other or unsafe or len(part) < 5: sys.exit(f"{what}: FAILED\n{text[-3000:]}\n{other} {unsafe}")
    print(f"{what}: accepted by {chk} in {time.time() - t:.0f} s", flush=True)

check("Game, Value, Bits, Symmetry, Checker, Position and the library", ["Position", "Symmetry", "Value"], library=True)
with ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
    done = [pool.submit(check, f"list {n.replace('_', '-')}", [f"build.Moves_{n}", f"build.Won_{n}"]) for n in lists]; [d.result() for d in done]
last = [m for m in ("Main", "Larger", "SmallBoards", "Examples") if os.path.exists(m + ".vo")] if not sys.argv[1:] else []
if last: check(", ".join(last), last)
print(f"{len(lists)} list{'s' * (len(lists) != 1)}" + (" and " + ", ".join(last) if last else "") + ": accepted. They assume the primitive integers and arrays of Coq and nothing else.")
