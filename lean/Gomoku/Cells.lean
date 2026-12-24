/-
Sets of cells as two machine words, and the 252 rows of five. Nothing here has to be trusted: every statement is proved.
-/
import Gomoku.Game
namespace Gomoku

/-- A set of cells. Cell (r, q) has the number 11 r + q. The numbers 0 … 63 are bits of the first word, 64 … 120 bits of the
second one. -/
structure Cells where
  lo : UInt64
  hi : UInt64
deriving DecidableEq, Inhabited

instance : Hashable Cells := ⟨fun s => mixHash (s.lo * 5871781006564002453) (s.hi * 7046029254386353131)⟩

namespace Cells

@[inline] def union (s t : Cells) : Cells := ⟨s.lo ||| t.lo, s.hi ||| t.hi⟩
@[inline] def diff (s t : Cells) : Cells := ⟨s.lo &&& ~~~t.lo, s.hi &&& ~~~t.hi⟩
@[inline] def disjoint (s t : Cells) : Bool := ((s.lo &&& t.lo) ||| (s.hi &&& t.hi)) == 0
@[inline] def isEmpty (s : Cells) : Bool := (s.lo ||| s.hi) == 0
def none : Cells := ⟨0, 0⟩

/-- The set with the only cell `i`. -/
@[inline] def bit (i : Nat) : Cells := if i < 64 then ⟨1 <<< i.toUInt64, 0⟩ else ⟨0, 1 <<< (i - 64).toUInt64⟩
@[inline] def put (s : Cells) (i : Nat) : Cells := s.union (bit i)
@[inline] def has (s : Cells) (i : Nat) : Bool :=
  if i < 64 then (s.lo >>> i.toUInt64) &&& 1 != 0 else (s.hi >>> (i - 64).toUInt64) &&& 1 != 0

/-! ### What the operations mean -/

theorem word_bit (x : UInt64) {i : Nat} (h : i < 64) : ((x >>> i.toUInt64) &&& 1 != 0) = x.toNat.testBit i := by
  have e : i.toUInt64.toNat = i := by simp [Nat.toUInt64]; omega
  rw [Bool.eq_iff_iff, bne_iff_ne, Nat.testBit, bne_iff_ne, Ne, Ne, ← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt h]
  rw [Nat.and_comm]; exact Iff.rfl

theorem has_eq (s : Cells) {i : Nat} (h : i < 128) :
    s.has i = if i < 64 then s.lo.toNat.testBit i else s.hi.toNat.testBit (i - 64) := by
  unfold has
  split
  · exact word_bit _ ‹_›
  · exact word_bit _ (by omega)

theorem has_union (s t : Cells) {i : Nat} (h : i < 128) : (s.union t).has i = (s.has i || t.has i) := by
  simp only [has_eq _ h, union, UInt64.toNat_or, Nat.testBit_or]; split <;> rfl

theorem word_diff (x y : UInt64) {i : Nat} (h : i < 64) :
    (x &&& ~~~y).toNat.testBit i = (x.toNat.testBit i && !y.toNat.testBit i) := by
  have l : y.toNat < 2 ^ 64 := y.toNat_lt
  have e : (~~~y).toNat = 2 ^ 64 - (y.toNat + 1) := by
    rw [UInt64.toNat_not]; simp only [UInt64.size]; omega
  rw [UInt64.toNat_and, Nat.testBit_and, e, Nat.testBit_two_pow_sub_succ l]; simp [h]

theorem has_diff (s t : Cells) {i : Nat} (h : i < 128) : (s.diff t).has i = (s.has i && !t.has i) := by
  simp only [has_eq _ h, diff]
  split
  · exact word_diff _ _ ‹_›
  · exact word_diff _ _ (by omega)

theorem word_one (i : Nat) {j : Nat} (h : j < 64) : ((1 : UInt64) <<< j.toUInt64).toNat.testBit i = decide (j = i) := by
  have e : j.toUInt64.toNat = j := by simp [Nat.toUInt64]; omega
  have p : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
  rw [UInt64.toNat_shiftLeft, e, Nat.mod_eq_of_lt h, show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt p, Nat.testBit_two_pow]

theorem has_bit {i j : Nat} (hi : i < 128) (hj : j < 128) : (bit j).has i = decide (i = j) := by
  rw [has_eq _ hi]; unfold bit
  split <;> split
  · rw [word_one _ ‹_›]; exact decide_eq_decide.mpr eq_comm
  · simp; omega
  · simp; omega
  · rw [word_one _ (by omega)]; exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

theorem has_put (s : Cells) {i j : Nat} (hi : i < 128) (hj : j < 128) : (s.put j).has i = (s.has i || decide (i = j)) := by
  rw [put, has_union _ _ hi, has_bit hi hj]

theorem has_none (i : Nat) (h : i < 128) : none.has i = false := by rw [has_eq _ h]; simp [none]

theorem word_ext {x y : UInt64} (h : ∀ i, i < 64 → x.toNat.testBit i = y.toNat.testBit i) : x = y := by
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  by_cases l : i < 64
  · exact h i l
  · have p : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt p)]

theorem ext_has {s t : Cells} (h : ∀ i, i < 128 → s.has i = t.has i) : s = t := by
  have e (i : Nat) (l : i < 128) := has_eq s l ▸ has_eq t l ▸ h i l
  cases s; cases t; congr 1 <;> apply word_ext <;> intro i l
  · simpa only [l, ite_true] using e i (by omega)
  · simpa only [show ¬ i + 64 < 64 by omega, ite_false, Nat.add_sub_cancel] using e (i + 64) (by omega)

theorem has_inter (s t : Cells) {i : Nat} (h : i < 128) : Cells.has ⟨s.lo &&& t.lo, s.hi &&& t.hi⟩ i = (s.has i && t.has i) := by
  simp only [has_eq _ h, UInt64.toNat_and, Nat.testBit_and]; split <;> rfl

theorem disjoint_iff (s t : Cells) : s.disjoint t = true ↔ ∀ i, i < 128 → s.has i = true → t.has i = false := by
  have e : s.disjoint t = true ↔ (⟨s.lo &&& t.lo, s.hi &&& t.hi⟩ : Cells) = none := by simp [disjoint, none]
  rw [e]; constructor
  · intro h i l a
    have := has_none i l; rw [← h, has_inter _ _ l, a] at this; simpa using this
  · intro h; apply ext_has; intro i l
    rw [has_none i l, has_inter _ _ l]
    cases a : s.has i with
    | false => rfl
    | true => simp [h i l a]

theorem isEmpty_iff (s : Cells) : s.isEmpty = true ↔ ∀ i, i < 128 → s.has i = false := by
  have e : s.isEmpty = true ↔ s = none := by cases s; simp [isEmpty, none]
  rw [e]; constructor
  · rintro rfl i l; exact has_none i l
  · intro h; apply ext_has; intro i l; rw [h i l, has_none i l]

end Cells
end Gomoku
