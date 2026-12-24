/-
From accepted lists of moves to a statement about the game.
-/
import Gomoku.Sound
import Gomoku.Symmetry
namespace Gomoku

/-- Black's first move f5, one cell beside the centre f6 = (5, 5). -/
def f5 : Cell := (4, 5)

/-- After 1.f5 and White's reply on the cell with number `r` Black can force five in a row with at most `n` more stones. The
board is written as the checker sees it: Black's stone on cell 49 = 11 · 4 + 5, White's stone on cell `r`. -/
def Won (n r : Nat) : Prop := WinsWithin n (abs (Cells.none.put 49) (Cells.none.put r))

theorem Won.of_list (moves : String) {n r : Nat} (h : accepts moves n (Cells.none.put 49) (Cells.none.put r) = true) : Won n r :=
  accepts_sound h
theorem Won.mono {n m r : Nat} (h : Won n r) (le : n ≤ m) : Won m r := WinsWithin.mono le h

theorem empty_eq : empty = abs Cells.none Cells.none := by
  funext c; unfold empty abs
  split
  · rename_i h
    have l := Nat.lt_trans (number_lt h) (show 121 < 128 by decide)
    rw [Cells.has_none _ l]; rfl
  · rfl

theorem after_f5 : after [f5] = abs (Cells.none.put 49) Cells.none := by
  show place empty f5 .black = _
  rw [empty_eq, place_black _ _ (by decide)]; rfl

theorem legal_after_f5 {r : Cell} (h : Legal (after [f5]) r) : OnBoard r ∧ number r ≠ 49 := by
  rw [after_f5, legal_abs] at h
  refine ⟨h.1, fun e => ?_⟩
  rw [e] at h; exact absurd h.2.1 (by decide)

theorem Won.after {n : Nat} {r : Cell} (h : Won n (number r)) (l : Legal (after [f5]) r) : WinsWithin n (after [f5, r]) := by
  have e : Gomoku.after [f5, r] = place (Gomoku.after [f5]) r .white := rfl
  rw [after_f5] at e l
  rw [e, place_white _ _ (legal_abs.mp l).1 (legal_abs.mp l).2.1]; exact h

/-- If Black wins after every reply in the columns a to f, he wins after every reply: the others are mirror images. -/
theorem all_replies {n : Nat} (h : ∀ i, i < 121 → i % 11 < 6 → i ≠ 49 → Won n i) (r : Cell) (l : Legal (after [f5]) r) :
    WinsWithin n (after [f5, r]) := by
  obtain ⟨b, ne⟩ := legal_after_f5 l
  have b' := b; obtain ⟨b1, b2, b3, b4⟩ := b'
  by_cases side : r.2 ≤ 5
  · exact (h _ (number_lt b) (by unfold number; omega) ne).after l
  · have l' : Legal (after [f5]) (mirror r) := by
      have := turn_mirror.legal l; rwa [← turn_mirror.after] at this
    obtain ⟨b, ne⟩ := legal_after_f5 l'
    have := turn_mirror.wins_after ((h _ (number_lt b) (by unfold number mirror; simp only; omega) ne).after l')
    simpa only [List.map_cons, List.map_nil, turn_mirror.inv, show mirror f5 = f5 from rfl] using this

/-- Black's first move `f` wins if he wins after every reply to it. White has only one stone then: no five. -/
theorem first_move {n : Nat} (h : ∀ r, Legal (after [f5]) r → WinsWithin n (after [f5, r])) : WinsWithin (n + 1) empty := by
  refine ⟨f5, by decide, .inr ⟨⟨(0, 0), by decide⟩, fun r l => ⟨?_, h r l⟩⟩⟩
  rintro ⟨c, d, hd, f⟩
  have f0 := (f 0 (by decide) (by decide)).2
  have f1 := (f 1 (by decide) (by decide)).2
  have one (x : Cell) (e : place (place empty f5 .black) r .white x = some .white) : x = r := by
    unfold place empty at e
    split at e
    · assumption
    · split at e <;> cases e
  have e := (one _ f0).trans (one _ f1).symm
  unfold along at e
  simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega

/-- `f` is a winning first move: after every legal reply Black needs at most `n` more stones. -/
def WinsWith (n : Nat) (f : Cell) : Prop := ∀ r, Legal (after [f]) r → WinsWithin n (after [f, r])

theorem Turn.first {t : Cell → Cell} (h : Turn t) {n : Nat} {f : Cell} (w : WinsWith n f) : WinsWith n (t f) := by
  intro r l
  have l' : Legal (Gomoku.after [f]) (t r) := by
    have := h.legal l; rw [← h.after] at this; simpa only [List.map_cons, List.map_nil, h.inv] using this
  simpa only [List.map_cons, List.map_nil, h.inv] using h.wins_after (w _ l')

end Gomoku
