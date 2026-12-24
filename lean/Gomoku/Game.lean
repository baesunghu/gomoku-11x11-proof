/-
Freestyle gomoku on the 11 × 11 board: the rules, and what "Black can force a win" means.

This file is the complete meaning of the theorems in `Main.lean`. To believe them you have to read the definitions of this
file and to trust Lean; nothing else in this project (prover, networks, certificates, search programs) can make a wrong
statement true. The definitions are the same as those of `formal/Game.v`, written down once more for Lean.
-/
namespace Gomoku

/-! ## The rules -/

/-- A cell is (row, column), both counted from 0. -/
abbrev Cell := Int × Int

inductive Color
  | black
  | white
deriving DecidableEq

/-- What lies on each cell; `none`: no stone. -/
abbrev Board := Cell → Option Color

def OnBoard (c : Cell) : Prop := 0 ≤ c.1 ∧ c.1 < 11 ∧ 0 ≤ c.2 ∧ c.2 < 11

def empty : Board := fun _ => none

/-- The board `b` with one more stone, of colour `x`, on the cell `c`. -/
def place (b : Board) (c : Cell) (x : Color) : Board := fun d => if d = c then some x else b d

/-- The `k`-th cell of the row that starts in `c` and runs in direction `d`. -/
def along (c d : Cell) (k : Int) : Cell := (c.1 + k * d.1, c.2 + k * d.2)

def directions : List Cell := [(0, 1), (1, 0), (1, 1), (1, -1)]

/-- Five in a row: five neighbouring cells of one row, column or diagonal carry stones of colour `x`.
Six or more in a row contain five, so they win as well (freestyle). -/
def Five (b : Board) (x : Color) : Prop :=
  ∃ c d, d ∈ directions ∧ ∀ k : Int, 0 ≤ k → k < 5 → OnBoard (along c d k) ∧ b (along c d k) = some x

/-- A stone may be put on every empty cell of the board. There are no forbidden moves. -/
def Legal (b : Board) (c : Cell) : Prop := OnBoard c ∧ b c = none

/-- The board after the moves in the list, `x` first. -/
def play : Color → Board → List Cell → Board
  | _, b, [] => b
  | .black, b, c :: l => play .white (place b c .black) l
  | .white, b, c :: l => play .black (place b c .white) l

/-- The position after the moves in the list, Black first. -/
def after (l : List Cell) : Board := play .black empty l

/-! ## Black can force a win -/

/-- Black, to move on the board `b`, can force a win: there is a legal move `c` after which either Black has five in a row,
or White has at least one legal reply (a full board would be a draw), no reply gives White five in a row, and after every
reply Black, to move again, can force a win. `inductive` makes sure that the win comes after finitely many moves. -/
inductive BlackWins : Board → Prop
  | now {b : Board} (c : Cell) : Legal b c → Five (place b c .black) .black → BlackWins b
  | later {b : Board} (c : Cell) : Legal b c →
      (∃ r, Legal (place b c .black) r) →
      (∀ r, Legal (place b c .black) r → ¬ Five (place (place b c .black) r .white) .white) →
      (∀ r, Legal (place b c .black) r → BlackWins (place (place b c .black) r .white)) →
      BlackWins b

/-- The same with a limit: Black, to move on the board `b`, can force five in a row with at most `n` more stones of his own. -/
def WinsWithin : Nat → Board → Prop
  | 0, _ => False
  | n + 1, b => ∃ c, Legal b c ∧
      (Five (place b c .black) .black ∨
        (∃ r, Legal (place b c .black) r) ∧
        ∀ r, Legal (place b c .black) r →
          ¬ Five (place (place b c .black) r .white) .white ∧ WinsWithin n (place (place b c .black) r .white))

/-! ## The same with an explicit strategy -/

/-- A strategy tells Black's next move from the replies that White has made so far (oldest first). -/
abbrev Strategy := List Cell → Cell

/-- The board after White's replies `ws`, Black to move, when Black follows `s` from the board `b`. -/
def boardAfter : Strategy → Board → List Cell → Board
  | _, b, [] => b
  | s, b, w :: ws => boardAfter (fun more => s (w :: more)) (place (place b (s []) .black) w .white) ws

/-- The replies can be played: each of them is legal at its time. -/
def Playable : Strategy → Board → List Cell → Prop
  | _, _, [] => True
  | s, b, w :: ws => Legal (place b (s []) .black) w ∧
      Playable (fun more => s (w :: more)) (place (place b (s []) .black) w .white) ws

/-- Black's next move is legal and makes five in a row. -/
def Finishes (s : Strategy) (b : Board) (ws : List Cell) : Prop :=
  Legal (boardAfter s b ws) (s ws) ∧ Five (place (boardAfter s b ws) (s ws) .black) .black

/-- The game goes on after Black's next move: it is legal, White has at least one legal reply to it (the board is not full,
that would be a draw), and no legal reply gives White five in a row. -/
def GoesOn (s : Strategy) (b : Board) (ws : List Cell) : Prop :=
  Legal (boardAfter s b ws) (s ws) ∧
  (∃ r, Legal (place (boardAfter s b ws) (s ws) .black) r) ∧
  ∀ r, Legal (place (boardAfter s b ws) (s ws) .black) r →
    ¬ Five (place (place (boardAfter s b ws) (s ws) .black) r .white) .white

/-- The first `n` replies out of an endless list. -/
def first (w : Nat → Cell) (n : Nat) : List Cell := (List.range n).map w

/-- `s` wins against everything that White can do: for every endless list of replies `w 0, w 1, w 2, …` there is a round `n`
such that, as long as White's replies are legal, the game goes on before round `n` and Black makes five in a row in round `n`. -/
def Winning (s : Strategy) (b : Board) : Prop :=
  ∀ w : Nat → Cell, ∃ n : Nat,
    (∀ m, m < n → Playable s b (first w m) → GoesOn s b (first w m)) ∧
    (Playable s b (first w n) → Finishes s b (first w n))

/-! ## Facts about the rules -/

instance : DecidablePred OnBoard := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (b : Board) (c : Cell) : Decidable (Legal b c) := inferInstanceAs (Decidable (_ ∧ _))

theorem BlackWins.of_within : ∀ {n : Nat} {b : Board}, WinsWithin n b → BlackWins b
  | _ + 1, _, ⟨c, l, .inl f⟩ => .now c l f
  | _ + 1, _, ⟨c, l, .inr ⟨e, h⟩⟩ => .later c l e (fun r hr => (h r hr).1) (fun r hr => .of_within (h r hr).2)

theorem WinsWithin.mono : ∀ {n m : Nat} {b : Board}, n ≤ m → WinsWithin n b → WinsWithin m b
  | n + 1, m, _, le, ⟨c, l, h⟩ => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨c, l, h.imp id fun ⟨e, h⟩ => ⟨e, fun r hr => ⟨(h r hr).1, (h r hr).2.mono (by omega)⟩⟩⟩

end Gomoku
