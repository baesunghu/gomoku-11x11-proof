"""Do the rules that the proof uses agree with a plain program and with a strong engine?

The proof is only as good as the definition of "five in a row" in formal/Game.v (Coq) and in lean/Gomoku/Game.lean (Lean).
SmallBoards.v and SmallBoards.lean contain programs that are proven to decide these definitions. Here Coq and Lean run them
  * on random boards, on boards with a row of four, five or six at a random place, and on boards where five stones reach the
    edge and go on in the next line; the answers are compared with a few lines of Python that search the rows, columns and
    diagonals of the board as text;
  * on the 65 games that the engine Rapfi has played against the proof (docs/rapfi_games.txt): every move must be on an empty
    cell of the board, and the last move, and no earlier one, must make five in a row.

    formal/verify.sh f5-a1                         once, to compile the files that are needed
    python3 tests/test_rules.py coq                less than a minute

    (cd lean && lake build SmallBoards)            the same for Lean
    python3 tests/test_rules.py lean               about two minutes
"""
import os, random, re, shutil, subprocess, sys, tempfile

N = 11; HOME = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/.."); rng = random.Random(11)
if len(sys.argv) < 2 or sys.argv[1] not in ("coq", "lean"): sys.exit(__doc__)
FOLDER = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else HOME + ("/formal" if sys.argv[1] == "coq" else "/lean")

# ---------- the plain program ----------
def lines(text):
    """The rows, columns and diagonals of a board that is given as 11 strings of 11 letters."""
    yield from text
    yield from ("".join(row[c] for row in text) for c in range(N))
    for s in range(-N + 1, N): yield "".join(text[r][r - s] for r in range(N) if 0 <= r - s < N)
    for s in range(2 * N - 1): yield "".join(text[r][s - r] for r in range(N) if 0 <= s - r < N)
def five(text, letter): return any(letter * 5 in line for line in lines(text))

# ---------- the boards and the games ----------
def boards():
    empty = lambda: [["."] * N for _ in range(N)]
    def noise(density): return [["." if rng.random() > density else rng.choice("BW") for _ in range(N)] for _ in range(N)]
    for density in (0.2, 0.4, 0.6, 0.8, 1.0):                                            # random stones
        for _ in range(40): yield noise(density)
    for length in (4, 5, 6):                                                             # a row of this length and few other stones
        for _ in range(60):
            dr, dc = rng.choice([(0, 1), (1, 0), (1, 1), (1, -1)]); x = rng.choice("BW"); r = c = -1
            while not (0 <= r < N and 0 <= c < N and 0 <= r + (length - 1) * dr < N and 0 <= c + (length - 1) * dc < N): r, c = rng.randrange(N), rng.randrange(N)
            b = noise(0.15)
            for k in range(length): b[r + k * dr][c + k * dc] = x
            yield b
    for r in range(N - 1):                                                               # five stones, but the edge lies between them
        for k in range(1, 5):
            for turned in (False, True):
                b = empty()
                for i in range(5):
                    y, x = divmod(r * N + N - k + i, N); y, x = (x, y) if turned else (y, x); b[y][x] = "B"
                yield b
tests = [["".join(row) for row in b] for b in boards()]; plain = [(five(t, "B"), five(t, "W")) for t in tests]
games = [line.split() for line in open(HOME + "/docs/rapfi_games.txt").read().split("\n\n", 1)[1].strip().split("\n")]
cell = lambda name: (int(name[1:]) - 1, ord(name[0]) - 97)

COQ = """From Coq Require Import ZArith List Bool.
Require Import Game SmallBoards.
Import ListNotations. Open Scope Z_scope.
(* the program rowb 11 5 decides the definition "five" of Game.v, freeb 11 decides "legal" *)
Lemma decides_five b x : rowb 11 5 b x = true <-> five b x.
Proof. exact (rowb_spec 11 5 b x eq_refl). Qed.
Lemma decides_legal b c : freeb 11 b c = true <-> legal b c.
Proof. exact (freeb_spec 11 b c). Qed.
Definition board_of (l : list (cell * color)) : board := fold_right (fun s b => place b (fst s) (snd s)) empty_board l.
Definition answers (l : list (cell * color)) := let b := board_of l in (rowb 11 5 b Black, rowb 11 5 b White).
(* the numbers of the moves that are not legal, and of those that make five in a row *)
Fixpoint replay (n : Z) (b : board) (x : color) (l : list cell) : list Z * list Z :=
  match l with
  | [] => ([], [])
  | c :: l => let b' := place b c x in let (bad, fives) := replay (n + 1) b' (match x with Black => White | White => Black end) l in
              ((if freeb 11 b c then bad else n :: bad), (if rowb 11 5 b' x then n :: fives else fives))
  end.
"""
LEAN = """import SmallBoards
open Gomoku Gomoku.Small
/- the program `row 11 5` decides the definition `Five` of Game.lean, `Small.Legal 11` is `Gomoku.Legal` -/
theorem decides_five (b : Board) (x : Color) : row 11 5 b x = true ↔ Gomoku.Five b x := row_iff (by decide)
theorem decides_legal (b : Board) (c : Cell) : Small.Legal 11 b c ↔ Gomoku.Legal b c := Iff.rfl
def boardOf (l : List (Cell × Color)) : Board := l.foldr (fun s b => place b s.1 s.2) empty
def answers (l : List (Cell × Color)) : Bool × Bool := (row 11 5 (boardOf l) .black, row 11 5 (boardOf l) .white)
/- the numbers of the moves that are not legal, and of those that make five in a row -/
def replay (n : Nat) (b : Board) (x : Color) : List Cell → List Nat × List Nat
  | [] => ([], [])
  | c :: l =>
    let b' := place b c x
    let (bad, fives) := replay (n + 1) b' (if x = .black then .white else .black) l
    (if Small.Legal 11 b c then bad else n :: bad, if row 11 5 b' x then n :: fives else fives)
"""
def show(xs, sep): return "[" + sep.join(xs) + "]"
def coq():
    stones = lambda t: show((f"(({r}, {c}), {'Black' if t[r][c] == 'B' else 'White'})" for r in range(N) for c in range(N) if t[r][c] != "."), "; ")
    source = COQ + "".join(f"Eval vm_compute in (map answers {show(map(stones, tests[i:i + 20]), '; ')}).\n" for i in range(0, len(tests), 20)) + \
        f"Eval vm_compute in (map (replay 1 empty_board Black) {show((show((str(cell(m)) for m in g), '; ') for g in games), '; ')}).\n"
    with tempfile.TemporaryDirectory() as d:
        for f in ("Game", "SmallBoards"): shutil.copy(f"{FOLDER}/{f}.vo", d)
        open(d + "/Rules.v", "w").write(source); program = ["coqc"] if shutil.which("coqc") else ["rocq", "c"]
        r = subprocess.run(program + ["-q", "-w", "-deprecated", "-R", ".", "", "Rules.v"], cwd=d, capture_output=True, text=True)
    if r.returncode: sys.exit("Coq stopped:\n" + (r.stdout + r.stderr)[-1500:])
    return ["".join(p.split("\n     : ")[0].split()).replace(";", ",") for p in r.stdout.split("     = ")[1:]]
def lean():
    stones = lambda t: show((f"(({r}, {c}), {'.black' if t[r][c] == 'B' else '.white'})" for r in range(N) for c in range(N) if t[r][c] != "."), ", ")
    source = LEAN + "".join(f"#eval ({show(map(stones, tests[i:i + 20]), ', ')} : List (List (Cell × Color))).map answers\n" for i in range(0, len(tests), 20)) + \
        f"#eval ({show((show((str(cell(m)) for m in g), ', ') for g in games), ', ')} : List (List Cell)).map (replay 1 empty .black)\n"
    with tempfile.TemporaryDirectory() as d:
        open(d + "/Rules.lean", "w").write(source); r = subprocess.run(["lake", "env", "lean", d + "/Rules.lean"], cwd=FOLDER, capture_output=True, text=True)
    if r.returncode: sys.exit("Lean stopped:\n" + (r.stdout + r.stderr)[-1500:])
    return ["[" + "".join(p.split()) for p in re.split(r"^\[", r.stdout, flags=re.M)[1:]]

out = coq() if sys.argv[1] == "coq" else lean(); name = {"coq": "Coq", "lean": "Lean"}[sys.argv[1]]; word = {"true": True, "false": False}
answers = [tuple(word[w] for w in pair.split(",")) for block in out[:-1] for pair in block[2:-2].split("),(")]; assert len(answers) == len(tests)
wrong = sum(a != b for a, b in zip(answers, plain)); good = out[-1] == "[" + ",".join(f"([],[{len(g)}])" for g in games) + "]"
print(f"{len(tests)} boards, {sum(map(any, plain))} of them with five in a row: {name} and Python disagree on {wrong}")
print(f"{len(games)} games against Rapfi, {sum(map(len, games))} moves: " + ("every move legal, five in a row with the last move and not before" if good else "NOT as they should be: " + out[-1][:300]))
sys.exit(bool(wrong) or not good)
