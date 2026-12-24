/-
Small examples that show what the definitions of `Gomoku/Game.lean` say. Nothing depends on this file: it is there for people
who want to see that `Five`, `BlackWins`, `WinsWithin` and `Winning` mean what they should. They are the examples of
`formal/Examples.v`. (`decide +kernel`: Lean's kernel computes the answer; `native_decide`: compiled code does, because there
are many cases.)
-/
import Gomoku
namespace Gomoku.Examples

/-! ## Questions that Lean can compute -/

theorem five_iff {b : Board} {x : Color} : Five b x ↔ ∃ i, i < 121 ∧ ∃ d ∈ directions, ∀ k : Nat, k < 5 →
    OnBoard (along (cellOf i) d k) ∧ b (along (cellOf i) d k) = some x := by
  constructor
  · rintro ⟨c, d, hd, h⟩
    have h0 := (h 0 (by decide) (by decide)).1; rw [along_zero] at h0
    exact ⟨number c, number_lt h0, d, hd, fun k hk => by rw [cellOf_number h0]; exact h k (by omega) (by omega)⟩
  · rintro ⟨i, -, d, hd, h⟩
    refine ⟨cellOf i, d, hd, fun k h1 h2 => ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    exact h n (by omega)

instance (b : Board) (x : Color) : Decidable (Five b x) := decidable_of_iff _ five_iff.symm

/-- To say something about all legal moves it is enough to look at the 121 cells. -/
theorem every_move {b : Board} {P : Cell → Prop} (h : ∀ i, i < 121 → Legal b (cellOf i) → P (cellOf i)) (r : Cell) (l : Legal b r) : P r := by
  have := h _ (number_lt l.1); rw [cellOf_number l.1] at this; exact this l

def withStones (x : Color) (l : List Cell) (b : Board) : Board := l.foldl (fun b c => place b c x) b

/-! ## Five in a row -/

/-- a row, at the edge -/
example : Five (withStones .black [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] empty) .black := by decide +kernel
/-- a column -/
example : Five (withStones .black [(6, 10), (7, 10), (8, 10), (9, 10), (10, 10)] empty) .black := by decide +kernel
/-- a diagonal -/
example : Five (withStones .black [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7)] empty) .black := by decide +kernel
/-- the other diagonal -/
example : Five (withStones .black [(4, 0), (3, 1), (2, 2), (1, 3), (0, 4)] empty) .black := by decide +kernel
/-- six win as well: freestyle -/
example : Five (withStones .black [(5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7)] empty) .black := by decide +kernel
/-- four are not enough -/
example : ¬ Five (withStones .black [(0, 0), (0, 1), (0, 2), (0, 3)] empty) .black := by decide +kernel
/-- nor five with a gap -/
example : ¬ Five (withStones .black [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5)] empty) .black := by decide +kernel
/-- nor five with a white stone among them -/
example : ¬ Five (withStones .white [(0, 2)] (withStones .black [(0, 0), (0, 1), (0, 3), (0, 4)] empty)) .black := by decide +kernel
/-- a row ends at the edge of the board -/
example : ¬ Five (withStones .black [(0, 8), (0, 9), (0, 10), (1, 0), (1, 1)] empty) .black := by decide +kernel

/-! ## Black can force a win -/

/-- Black, to move, has four in a row and a free cell at one end: he wins at once. -/
example : BlackWins (withStones .white [(1, 0), (1, 1), (1, 2), (1, 3)] (withStones .black [(0, 0), (0, 1), (0, 2), (0, 3)] empty)) :=
  .now (0, 4) (by decide +kernel) (by decide +kernel)

/-- `WinsWithin` counts the stones that Black still needs. With three in a row and room on both sides it takes two more … -/
def openThree : Board := withStones .white [(0, 0), (0, 2), (0, 4)] (withStones .black [(5, 4), (5, 5), (5, 6)] empty)
example : WinsWithin 2 openThree := by
  refine ⟨(5, 7), by decide +kernel, .inr ⟨⟨(10, 10), by decide +kernel⟩, ?_⟩⟩
  let last (r : Cell) : Cell := if r = (5, 3) then (5, 8) else (5, 3)
  have key : ∀ r, Legal (place openThree (5, 7) .black) r → ¬ Five (place (place openThree (5, 7) .black) r .white) .white ∧
      Legal (place (place openThree (5, 7) .black) r .white) (last r) ∧
      Five (place (place (place openThree (5, 7) .black) r .white) (last r) .black) .black := every_move (by native_decide)
  exact fun r l => ⟨(key r l).1, last r, (key r l).2.1, .inl (key r l).2.2⟩
/-- … and one is not enough. -/
example : ¬ WinsWithin 1 openThree := by
  have key : ∀ c, Legal openThree c → ¬ Five (place openThree c .black) .black := every_move (by native_decide)
  rintro ⟨c, l, f | ⟨⟨r, hr⟩, h⟩⟩
  · exact key c l f
  · exact (h r hr).2

/-- White has four in a row with both ends free, and Black, to move, has no four: Black cannot force a win. -/
def openFour : Board := withStones .white [(5, 3), (5, 4), (5, 5), (5, 6)] (withStones .black [(0, 0), (0, 2), (0, 4)] empty)
example : ¬ BlackWins openFour := by
  let answer (c : Cell) : Cell := if c = (5, 2) then (5, 7) else (5, 2)
  have key : ∀ c, Legal openFour c → ¬ Five (place openFour c .black) .black ∧ Legal (place openFour c .black) (answer c) ∧
      Five (place (place openFour c .black) (answer c) .white) .white := every_move (by native_decide)
  intro h
  cases h with
  | now c l f => exact (key c l).1 f
  | later c l _ no _ => exact no _ (key c l).2.1 (key c l).2.2

/-- A full board is a draw: Black, to move, cannot force a win any more … -/
example (b : Board) (full : ∀ c, OnBoard c → b c ≠ none) : ¬ BlackWins b := by
  intro h
  cases h with
  | now c l _ => exact full c l.1 l.2
  | later c l _ _ _ => exact full c l.1 l.2

/-- … and a move that fills the board without five in a row does not win either. -/
theorem last_move (b : Board) (c : Cell) (full : ∀ d, OnBoard d → d ≠ c → b d ≠ none) (no : ¬ Five (place b c .black) .black) :
    ¬ BlackWins b := by
  have only (d : Cell) (l : Legal b d) : d = c := Classical.byContradiction fun e => full d l.1 e l.2
  intro h
  cases h with
  | now d l f => rw [only d l] at f; exact no f
  | later d l e _ _ =>
    obtain ⟨r, on, free⟩ := e
    unfold place at free
    split at free
    · cases free
    · rename_i ne; exact full r on (only d l ▸ ne) free

/-- The same for strategies: filling the board is not winning. (The first version of this definition in Coq got this wrong.) -/
example (b : Board) (c : Cell) (full : ∀ d, OnBoard d → d ≠ c → b d ≠ none) (no : ¬ Five (place b c .black) .black) :
    ¬ ∃ s, Winning s b := fun h => last_move b c full no (blackWins_iff_strategy.mpr h)

end Gomoku.Examples
