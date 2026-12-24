/-
A test of the definitions with games whose result is known. `Gomoku/Game.lean` fixes the size of the board (11) and the
length of a row (5). Here the same definitions are written with both numbers left open. `same` shows that 11 and 5 give back
the definition of the theorem; 3 and 3 give tic-tac-toe, where Black cannot force a win, as everybody knows; and with three
in a row on a 4 × 4 board he can. Nothing depends on this file.
-/
import Gomoku
namespace Gomoku.Small

/-! ## The definitions of `Game.lean`, for `n × n` boards and `k` in a row -/

def OnBoard (n : Int) (c : Cell) : Prop := 0 ≤ c.1 ∧ c.1 < n ∧ 0 ≤ c.2 ∧ c.2 < n

def Row (n k : Int) (b : Board) (x : Color) : Prop :=
  ∃ c d, d ∈ directions ∧ ∀ i : Int, 0 ≤ i → i < k → OnBoard n (along c d i) ∧ b (along c d i) = some x

def Legal (n : Int) (b : Board) (c : Cell) : Prop := OnBoard n c ∧ b c = none

inductive BlackWins (n k : Int) : Board → Prop
  | now {b : Board} (c : Cell) : Legal n b c → Row n k (place b c .black) .black → BlackWins n k b
  | later {b : Board} (c : Cell) : Legal n b c →
      (∃ r, Legal n (place b c .black) r) →
      (∀ r, Legal n (place b c .black) r → ¬ Row n k (place (place b c .black) r .white) .white) →
      (∀ r, Legal n (place b c .black) r → BlackWins n k (place (place b c .black) r .white)) →
      BlackWins n k b

/-- With 11 and 5 this is the definition that the theorem uses. -/
theorem same {b : Board} : Gomoku.BlackWins b ↔ BlackWins 11 5 b := by
  constructor <;> intro h <;> induction h with
  | now c l f => exact .now c l f
  | later c l e no _ ih => exact .later c l e no ih

/-! ## A program that tries everything -/

def cells (n : Int) : List Cell := 
  (List.range n.toNat).flatMap fun (r : Nat) => (List.range n.toNat).map fun (q : Nat) => ((r : Int), (q : Int))

theorem mem_cells {n : Int} {c : Cell} : c ∈ cells n ↔ OnBoard n c := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range, OnBoard]
  constructor
  · rintro ⟨r, hr, q, hq, rfl⟩; simp only; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨c.1.toNat, by omega, c.2.toNat, by omega, Prod.ext (by simp only; omega) (by simp only; omega)⟩

instance (n : Int) (c : Cell) : Decidable (OnBoard n c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (n : Int) (b : Board) (c : Cell) : Decidable (Legal n b c) := inferInstanceAs (Decidable (_ ∧ _))

def row (n k : Int) (b : Board) (x : Color) : Bool :=
  (cells n).any fun c => directions.any fun d => (List.range k.toNat).all fun i =>
    decide (OnBoard n (along c d i)) && decide (b (along c d i) = some x)

theorem row_iff {n k : Int} (hk : 0 < k) {b : Board} {x : Color} : row n k b x = true ↔ Row n k b x := by
  simp only [row, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, -, d, hd, h⟩
    refine ⟨c, d, hd, fun i h1 h2 => ?_⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    exact h m (by omega)
  · rintro ⟨c, d, hd, h⟩
    have h0 := (h 0 (by omega) hk).1
    rw [along_zero] at h0
    exact ⟨c, mem_cells.mpr h0, d, hd, fun i hi => h i (by omega) (by omega)⟩

/-- Can Black, to move, force a win with at most `f` more stones? -/
def wins (n k : Int) : Nat → Board → Bool
  | 0, _ => false
  | f + 1, b => (cells n).any fun c => decide (Legal n b c) &&
      (row n k (place b c .black) .black ||
        (((cells n).any fun r => decide (Legal n (place b c .black) r)) &&
          (cells n).all fun r => !decide (Legal n (place b c .black) r) ||
            (!row n k (place (place b c .black) r .white) .white && wins n k f (place (place b c .black) r .white))))

/-- Black to move: can White always prevent a win of Black, when the board is full after at most `f` more black stones? -/
def holds (n k : Int) : Nat → Board → Bool
  | 0, _ => false
  | f + 1, b => (cells n).all fun c => !decide (Legal n b c) ||
      (!row n k (place b c .black) .black &&
        (((cells n).all fun r => !decide (Legal n (place b c .black) r)) ||
          (cells n).any fun r => decide (Legal n (place b c .black) r) &&
            (row n k (place (place b c .black) r .white) .white || holds n k f (place (place b c .black) r .white))))

theorem wins_sound {n k : Int} (hk : 0 < k) : ∀ (f : Nat) (b : Board), wins n k f b = true → BlackWins n k b
  | f + 1, b, h => by
    simp only [wins, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    obtain ⟨c, -, l, w | ⟨⟨r, -, lr⟩, h⟩⟩ := h
    · exact .now c l ((row_iff hk).mp w)
    · have all q (lq : Legal n (place b c .black) q) := (h q (mem_cells.mpr lq.1)).resolve_left (not_not_intro lq)
      refine .later c l ⟨r, lr⟩ (fun q lq w => ?_) (fun q lq => wins_sound hk f _ (all q lq).2)
      have := (all q lq).1; rw [(row_iff hk).mpr w] at this; cases this

theorem holds_sound {n k : Int} (hk : 0 < k) : ∀ (f : Nat) (b : Board), holds n k f b = true → ¬ BlackWins n k b
  | f + 1, b, h, w => by
    simp only [holds, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    cases w with
    | now c l five =>
      have := ((h c (mem_cells.mpr l.1)).resolve_left (not_not_intro l)).1
      rw [(row_iff hk).mpr five] at this; cases this
    | later c l e no all =>
      obtain ⟨-, full | ⟨r, -, lr, w | w⟩⟩ := (h c (mem_cells.mpr l.1)).resolve_left (not_not_intro l)
      · obtain ⟨r, lr⟩ := e; exact full r (mem_cells.mpr lr.1) lr
      · exact no r lr ((row_iff hk).mp w)
      · exact holds_sound hk f _ w (all r lr)

/-! ## Games with a known result -/

/-- Tic-tac-toe: Black cannot force a win. -/
theorem tic_tac_toe : ¬ BlackWins 3 3 empty := holds_sound (by decide) 5 _ (by native_decide)

/-- Three in a row on a 4 × 4 board: Black can. -/
theorem three_on_four : BlackWins 4 3 empty := wins_sound (by decide) 3 _ (by native_decide)

end Gomoku.Small
