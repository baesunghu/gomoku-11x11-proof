/-
What the sets of cells of the checker have to do with the board of the rules. Nothing here has to be trusted.
-/
import Gomoku.Checker
namespace Gomoku
open Cells

/-! ## Numbers and coordinates -/

theorem number_lt {c : Cell} (h : OnBoard c) : number c < 121 := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold number; omega
theorem onBoard_cellOf {i : Nat} (h : i < 121) : OnBoard (cellOf i) := by
  unfold OnBoard cellOf; simp only; omega
theorem cellOf_number {c : Cell} (h : OnBoard c) : cellOf (number c) = c := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold cellOf number; ext <;> simp only <;> omega
theorem number_cellOf {i : Nat} (h : i < 121) : number (cellOf i) = i := by
  unfold cellOf number; simp only; omega
theorem number_inj {c d : Cell} (hc : OnBoard c) (hd : OnBoard d) (h : number c = number d) : c = d := by
  rw [← cellOf_number hc, ← cellOf_number hd, h]

/-! ## The rows of five cells -/

theorem has_rowFrom {c d : Cell} (h : ∀ k : Int, 0 ≤ k → k < 5 → OnBoard (along c d k)) {i : Nat} (hi : i < 128) :
    (rowFrom c d).has i = true ↔ ∃ k : Int, 0 ≤ k ∧ k < 5 ∧ i = number (along c d k) := by
  have l (k : Int) (a : 0 ≤ k) (b : k < 5) : number (along c d k) < 128 := Nat.lt_trans (number_lt (h k a b)) (by decide)
  unfold rowFrom
  rw [has_put _ hi (l 4 (by decide) (by decide)), has_put _ hi (l 3 (by decide) (by decide)), has_put _ hi (l 2 (by decide) (by decide)),
    has_put _ hi (l 1 (by decide) (by decide)), has_put _ hi (l 0 (by decide) (by decide)), has_none i hi]
  simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((((e | e) | e) | e) | e)
    · exact ⟨0, by decide, by decide, e⟩
    · exact ⟨1, by decide, by decide, e⟩
    · exact ⟨2, by decide, by decide, e⟩
    · exact ⟨3, by decide, by decide, e⟩
    · exact ⟨4, by decide, by decide, e⟩
  · rintro ⟨k, a, b, e⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [e, true_or, or_true]

theorem along_zero (c d : Cell) : along c d 0 = c := by unfold along; ext <;> simp

theorem mem_rows {w : Cells} :
    w ∈ rows ↔ ∃ c d, d ∈ directions ∧ (∀ k : Int, 0 ≤ k → k < 5 → OnBoard (along c d k)) ∧ w = rowFrom c d := by
  unfold rows starts
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, hi, d, ⟨hd, h4⟩, rfl⟩, rfl⟩
    refine ⟨_, _, hd, fun k a b => ?_, rfl⟩
    have h0 := onBoard_cellOf hi
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    unfold OnBoard along at *
    rcases hd with rfl | rfl | rfl | rfl <;> simp only at * <;> omega
  · rintro ⟨c, d, hd, h, rfl⟩
    have h0 := h 0 (by decide) (by decide); rw [along_zero] at h0
    exact ⟨(c, d), ⟨number c, number_lt h0, d, ⟨hd, by rw [cellOf_number h0]; exact h 4 (by decide) (by decide)⟩, by rw [cellOf_number h0]⟩, rfl⟩

/-- A row has no cell beyond the board. -/
theorem row_lt {w : Cells} (h : w ∈ rows) {i : Nat} (hi : i < 128) (e : w.has i = true) : i < 121 := by
  obtain ⟨c, d, -, b, rfl⟩ := mem_rows.mp h
  obtain ⟨k, a1, a2, rfl⟩ := (has_rowFrom b hi).mp e
  exact number_lt (b k a1 a2)

theorem rowsAt_eq {i : Nat} (h : i < 121) : rowsAt i = rows.filter fun w => w.has i := by
  unfold rowsAt through; simp [Array.getD, h]

theorem mem_rowsAt {i : Nat} (h : i < 121) {w : Cells} : w ∈ rowsAt i ↔ w ∈ rows ∧ w.has i = true := by
  rw [rowsAt_eq h, List.mem_filter]

/-! ## The board of two sets of cells -/

/-- `a`: Black's stones, `d`: White's stones. -/
def abs (a d : Cells) : Board := fun c =>
  if OnBoard c then if a.has (number c) then some .black else if d.has (number c) then some .white else .none else .none

theorem legal_abs {a d : Cells} {c : Cell} : Legal (abs a d) c ↔ OnBoard c ∧ a.has (number c) = false ∧ d.has (number c) = false := by
  unfold Legal abs
  constructor
  · rintro ⟨h, e⟩; simp only [h, ite_true] at e
    cases ha : a.has (number c) <;> cases hd : d.has (number c) <;> simp_all
  · rintro ⟨h, ha, hd⟩; simp [h, ha, hd]

theorem place_black (a d : Cells) {x : Cell} (h : OnBoard x) : place (abs a d) x .black = abs (a.put (number x)) d := by
  funext c; unfold place abs
  by_cases e : c = x
  · subst e; simp [h, has_put a (Nat.lt_trans (number_lt h) (by decide)) (Nat.lt_trans (number_lt h) (by decide))]
  · rw [ite_eq_right e]
    by_cases b : OnBoard c
    · have n : number c ≠ number x := fun q => e (number_inj b h q)
      simp only [b, ite_true, has_put a (Nat.lt_trans (number_lt b) (by decide)) (Nat.lt_trans (number_lt h) (by decide)), n, decide_false, Bool.or_false]
    · simp only [b, ite_false]

theorem place_white (a d : Cells) {x : Cell} (h : OnBoard x) (ha : a.has (number x) = false) :
    place (abs a d) x .white = abs a (d.put (number x)) := by
  funext c; unfold place abs
  by_cases e : c = x
  · subst e; simp [h, ha, has_put d (Nat.lt_trans (number_lt h) (by decide)) (Nat.lt_trans (number_lt h) (by decide))]
  · rw [ite_eq_right e]
    by_cases b : OnBoard c
    · have n : number c ≠ number x := fun q => e (number_inj b h q)
      simp only [b, ite_true, has_put d (Nat.lt_trans (number_lt b) (by decide)) (Nat.lt_trans (number_lt h) (by decide)), n, decide_false, Bool.or_false]
    · simp only [b, ite_false]

/-- A row full of black stones is a five of Black. -/
theorem five_black {a d w : Cells} (hw : w ∈ rows) (h : ∀ i, i < 121 → w.has i = true → a.has i = true) : Five (abs a d) .black := by
  obtain ⟨c, e, he, b, rfl⟩ := mem_rows.mp hw
  refine ⟨c, e, he, fun k h1 h2 => ⟨b k h1 h2, ?_⟩⟩
  have l := number_lt (b k h1 h2)
  have := h _ l ((has_rowFrom b (Nat.lt_trans l (by decide))).mpr ⟨k, h1, h2, rfl⟩)
  simp [abs, b k h1 h2, this]

/-- A five of White is a row full of white stones. -/
theorem five_white {a d : Cells} (h : Five (abs a d) .white) :
    ∃ w ∈ rows, ∀ i, i < 121 → w.has i = true → a.has i = false ∧ d.has i = true := by
  obtain ⟨c, e, he, h⟩ := h
  have b (k : Int) (h1 : 0 ≤ k) (h2 : k < 5) := (h k h1 h2).1
  refine ⟨rowFrom c e, mem_rows.mpr ⟨c, e, he, b, rfl⟩, fun i hi m => ?_⟩
  obtain ⟨k, h1, h2, rfl⟩ := (has_rowFrom b (Nat.lt_trans hi (by decide))).mp m
  have := (h k h1 h2).2
  unfold abs at this; simp only [b k h1 h2, ite_true] at this
  cases x : a.has (number (along c e k)) <;> cases y : d.has (number (along c e k)) <;> simp_all

end Gomoku
