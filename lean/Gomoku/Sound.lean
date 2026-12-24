/-
The checker is right: if it accepts, Black can force five in a row with at most `n` more stones. Nothing here has to be
trusted: every statement is proved.
-/
import Gomoku.Board
namespace Gomoku
open Cells

/-! ## Holes -/

/-- The row `w` lacks only the cell `h` to be full of stones of `s`, and has no stone of `o`. -/
def Hole (w s o : Cells) (h : Nat) : Prop :=
  h < 121 ∧ w.has h = true ∧ s.has h = false ∧ ∀ i, i < 121 → w.has i = true → o.has i = false ∧ (s.has i = true ∨ i = h)

theorem one_bit : ∀ h, h < 121 → one (bit h) = h := by decide +kernel

theorem word_log_lt (x : UInt64) : x.log2.toNat < 64 := by
  have e : x.log2.toNat = x.toNat.log2 := rfl
  rw [e]
  by_cases z : x.toNat = 0
  · rw [z]; decide
  · exact (Nat.log2_lt z).mpr x.toNat_lt

theorem one_spec {s : Cells} (h : one s ≠ 255) : one s < 128 ∧ s = bit (one s) := by
  obtain ⟨lo, hi⟩ := s
  have l1 := word_log_lt lo
  have l2 := word_log_lt hi
  have b1 : bit lo.log2.toNat = ⟨1 <<< lo.log2.toNat.toUInt64, 0⟩ := by unfold bit; rw [ite_eq_left l1]
  have b2 : bit (hi.log2.toNat + 64) = ⟨0, 1 <<< hi.log2.toNat.toUInt64⟩ := by
    unfold bit; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  unfold one at h ⊢; simp only at h ⊢
  generalize hi.log2.toNat = j at *
  generalize lo.log2.toNat = i at *
  split at h
  · rename_i e
    split at h
    · rename_i e2
      rw [ite_eq_left e, ite_eq_left e2, b1, ← eq_of_beq e2, eq_of_beq e]
      exact ⟨by omega, rfl⟩
    · exact absurd rfl h
  · rename_i e
    split at h
    · rename_i e1
      split at h
      · rename_i e2
        rw [ite_eq_right e, ite_eq_left e1, ite_eq_left e2, b2, ← eq_of_beq e2, eq_of_beq e1]
        exact ⟨by omega, rfl⟩
      · exact absurd rfl h
    · exact absurd rfl h

theorem hole_iff {w s o : Cells} (hw : w ∈ rows) {h : Nat} :
    Hole w s o h ↔ w.disjoint o = true ∧ one (w.diff s) = h ∧ h ≠ 255 := by
  constructor
  · rintro ⟨l, a, b, c⟩
    refine ⟨(disjoint_iff _ _).mpr fun i hi e => (c i (row_lt hw hi e) e).1, ?_, by omega⟩
    rw [← one_bit h l]; congr 1; apply ext_has; intro i hi
    rw [has_diff _ _ hi, has_bit hi (by omega)]
    cases e : w.has i with
    | false => simp; rintro rfl; simp_all
    | true =>
      rcases (c i (row_lt hw hi e) e).2 with e2 | rfl
      · simp [e2]; rintro rfl; simp_all
      · simp [b]
  · rintro ⟨dj, e, n⟩
    obtain ⟨l, q⟩ := one_spec (e ▸ n : one (w.diff s) ≠ 255)
    rw [e] at l q
    have m (i : Nat) (hi : i < 128) : (w.has i && !s.has i) = decide (i = h) := by rw [← has_diff _ _ hi, q, has_bit hi l]
    have mh := m h l; simp at mh
    refine ⟨row_lt hw l mh.1, mh.1, mh.2, fun i hi e2 => ⟨(disjoint_iff _ _).mp dj i (by omega) e2, ?_⟩⟩
    have := m i (by omega); rw [e2] at this
    cases e3 : s.has i with
    | true => exact .inl rfl
    | false => right; simpa [e3] using this

/-- What the number `res` tells about the holes of the rows in `l` when `acc` was known before: there is none, there are two
different ones, or it is the only one. -/
def Found (s o : Cells) (l : List Cells) (acc res : Nat) : Prop :=
  (res = 255 ∧ acc = 255 ∧ ∀ w ∈ l, ∀ h, ¬ Hole w s o h) ∨
  (res = 254 ∧ ∃ h1 h2, h1 ≠ h2 ∧ (h1 = acc ∧ acc < 121 ∨ ∃ w ∈ l, Hole w s o h1) ∧ ∃ w ∈ l, Hole w s o h2) ∨
  (res < 121 ∧ (res = acc ∨ ∃ w ∈ l, Hole w s o res) ∧ (acc = 255 ∨ acc = res) ∧ ∀ w ∈ l, ∀ h, Hole w s o h → h = res)

theorem holes_found (s o : Cells) : ∀ (l : List Cells), (∀ w ∈ l, w ∈ rows) → ∀ acc, acc = 255 ∨ acc < 121 →
    Found s o l acc (holes s o l acc) := by
  intro l
  induction l with
  | nil =>
    intro _ acc ha
    rcases ha with rfl | ha
    · left; simp [holes]
    · right; right; simp [holes, ha]
  | cons w r ih =>
    intro hl acc ha
    have hw := hl w (by simp)
    have hr : ∀ w ∈ r, w ∈ rows := fun v hv => hl v (by simp [hv])
    have wide {h : Nat} : (∃ v ∈ r, Hole v s o h) → ∃ v ∈ w :: r, Hole v s o h := fun ⟨v, a, b⟩ => ⟨v, by simp [a], b⟩
    -- a row without a hole changes nothing
    have skip (no : ∀ h, ¬ Hole w s o h) : Found s o (w :: r) acc (holes s o r acc) := by
      rcases ih hr acc ha with ⟨h1, h2, h3⟩ | ⟨h1, x, y, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact .inl ⟨h1, h2, fun v hv h => (List.mem_cons.mp hv).elim (fun q => q ▸ no h) (h3 v · h)⟩
      · exact .inr (.inl ⟨h1, x, y, h2, h3.imp id wide, wide h4⟩)
      · exact .inr (.inr ⟨h1, h2.imp id wide, h3, fun v hv h hh =>
          (List.mem_cons.mp hv).elim (fun q => absurd (q ▸ hh) (no h)) (h4 v · h hh)⟩)
    unfold holes
    split
    · rename_i dj
      simp only
      split
      · rename_i e
        exact skip fun h hh => (((hole_iff hw).mp hh).2.1 ▸ ((hole_iff hw).mp hh).2.2) (eq_of_beq e)
      · rename_i e
        have e : one (w.diff s) ≠ 255 := fun q => e (by rw [q]; rfl)
        have hh := (hole_iff hw).mpr ⟨dj, rfl, e⟩
        have only (h : Nat) (q : Hole w s o h) : h = one (w.diff s) := ((hole_iff hw).mp q).2.1.symm
        generalize one (w.diff s) = h at *
        split
        · rename_i e2
          rcases ih hr h (.inr hh.1) with ⟨h1, h2, h3⟩ | ⟨h1, x, y, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · exact absurd h2 e
          · refine .inr (.inl ⟨h1, x, y, h2, .inr ?_, wide h4⟩)
            rcases h3 with ⟨rfl, -⟩ | h3
            · exact ⟨w, by simp, hh⟩
            · exact wide h3
          · have h3 := h3.resolve_left e
            refine .inr (.inr ⟨h1, .inr ⟨w, by simp, h3 ▸ hh⟩, ?_, fun v hv k hk => ?_⟩)
            · rw [← h3]; simpa using e2
            · rcases List.mem_cons.mp hv with rfl | hv
              · rw [← h3]; exact only k hk
              · exact h4 v hv k hk
        · rename_i e2
          simp at e2
          exact .inr (.inl ⟨rfl, acc, h, e2.2, .inl ⟨rfl, ha.resolve_left e2.1⟩, w, by simp, hh⟩)
    · rename_i dj
      exact skip fun h hh => dj ((hole_iff hw).mp hh).1

/-- The same for the rows through one cell. -/
theorem holesAt_found (s o : Cells) {x : Nat} (hx : x < 121) :
    (holesAt x s o = 255 ∧ ∀ w ∈ rows, w.has x = true → ∀ h, ¬ Hole w s o h) ∨
    (holesAt x s o = 254 ∧ ∃ h1 h2, h1 ≠ h2 ∧ (∃ w ∈ rows, Hole w s o h1) ∧ ∃ w ∈ rows, Hole w s o h2) ∨
    (holesAt x s o < 121 ∧ (∃ w ∈ rows, Hole w s o (holesAt x s o)) ∧
      ∀ w ∈ rows, w.has x = true → ∀ h, Hole w s o h → h = holesAt x s o) := by
  have small {h : Nat} : (∃ w ∈ rowsAt x, Hole w s o h) → ∃ w ∈ rows, Hole w s o h := fun ⟨w, a, b⟩ => ⟨w, ((mem_rowsAt hx).mp a).1, b⟩
  rcases holes_found s o (rowsAt x) (fun w hw => ((mem_rowsAt hx).mp hw).1) 255 (.inl rfl) with
    ⟨h1, -, h3⟩ | ⟨h1, y, z, h2, h3, h4⟩ | ⟨h1, h2, -, h4⟩
  · exact .inl ⟨h1, fun w hw hh => h3 w ((mem_rowsAt hx).mpr ⟨hw, hh⟩)⟩
  · exact .inr (.inl ⟨h1, y, z, h2, small (h3.resolve_left (by omega)), small h4⟩)
  · refine .inr (.inr ⟨h1, small (h2.resolve_left fun q => ?_), fun w hw hh => h4 w ((mem_rowsAt hx).mpr ⟨hw, hh⟩)⟩)
    rw [q] at h1; omega

/-! ## Rounds -/

/-- What the checker knows when Black is to move: no cell is used twice, White has no five, and the only cell where White
could complete one is `must` (255: there is none). -/
structure Good (a d : Cells) (must : Nat) : Prop where
  apart : ∀ i, i < 121 → a.has i = true → d.has i = false
  noFive : ∀ w ∈ rows, ¬ ∀ i, i < 121 → w.has i = true → d.has i = true
  threat : ∀ w ∈ rows, ∀ h, Hole w d a h → h = must

/-- Black (stones `a`) may put a stone on `x`. -/
structure Move (a d : Cells) (must x : Nat) : Prop where
  lt : x < 121
  black : a.has x = false
  white : d.has x = false
  must : must = 255 ∨ must = x

/-- White may answer on `r` when Black's stones are `b`. -/
structure Free (b d : Cells) (r : Nat) : Prop where
  lt : r < 121
  black : b.has r = false
  white : d.has r = false

theorem has_put' (s : Cells) {i x : Nat} (hi : i < 121) (hx : x < 121) : (s.put x).has i = (s.has i || decide (i = x)) :=
  has_put s (by omega) (by omega)

theorem has_put_false {s : Cells} {i x : Nat} (hi : i < 121) (hx : x < 121) (h : (s.put x).has i = false) : s.has i = false ∧ i ≠ x := by
  rw [has_put' _ hi hx] at h; simpa using h
theorem has_put_true {s : Cells} {i x : Nat} (hi : i < 121) (hx : x < 121) (h : (s.put x).has i = true) : s.has i = true ∨ i = x := by
  rw [has_put' _ hi hx] at h; simpa using h

/-- White cannot threaten to complete a row on a free cell after Black's move `x`. -/
theorem Move.off {a d : Cells} {must x r : Nat} (m : Move a d must x) (f : Free (a.put x) d r) : r ≠ must := by
  intro e
  have := f.lt
  have := (has_put_false f.lt m.lt f.black).2
  rcases m.must with p | p <;> omega

/-- After Black's move `x` no reply `r` completes a white row. -/
theorem no_full_row {a d : Cells} {must x r : Nat} (g : Good a d must) (m : Move a d must x) (f : Free (a.put x) d r) {w : Cells}
    (hw : w ∈ rows) (h : ∀ i, i < 121 → w.has i = true → (d.put r).has i = true) : False := by
  have new (i : Nat) (hi : i < 121) (e : w.has i = true) : d.has i = true ∨ i = r := has_put_true hi f.lt (h i hi e)
  cases e : w.has r with
  | true =>
    refine m.off f (g.threat w hw r ⟨f.lt, e, f.white, fun i hi e => ⟨?_, new i hi e⟩⟩)
    rcases new i hi e with q | rfl
    · cases e2 : a.has i with
      | false => rfl
      | true => rw [g.apart i hi e2] at q; cases q
    · exact (has_put_false hi m.lt f.black).1
  | false =>
    refine g.noFive w hw fun i hi e2 => (new i hi e2).resolve_right ?_
    rintro rfl; rw [e] at e2; cases e2

theorem no_white_five {a d : Cells} {must x r : Nat} (g : Good a d must) (m : Move a d must x) (f : Free (a.put x) d r) :
    ¬ Five (abs (a.put x) (d.put r)) .white := fun h =>
  let ⟨_, hw, h⟩ := five_white h
  no_full_row g m f hw fun i hi e => (h i hi e).2

/-- Black plays `x`; if he wins after every reply, he wins. -/
theorem step {a d : Cells} {must x n : Nat} (g : Good a d must) (m : Move a d must x) (e : ∃ r, Free (a.put x) d r)
    (h : ∀ r, Free (a.put x) d r → WinsWithin n (abs (a.put x) (d.put r))) : WinsWithin (n + 1) (abs a d) := by
  have board := onBoard_cellOf m.lt
  have num := number_cellOf m.lt
  have after : place (abs a d) (cellOf x) .black = abs (a.put x) d := by rw [place_black _ _ board, num]
  refine ⟨cellOf x, legal_abs.mpr ⟨board, by rw [num]; exact m.black, by rw [num]; exact m.white⟩, .inr ?_⟩
  rw [after]
  constructor
  · obtain ⟨r, f⟩ := e
    exact ⟨cellOf r, legal_abs.mpr ⟨onBoard_cellOf f.lt, by rw [number_cellOf f.lt]; exact f.black, by rw [number_cellOf f.lt]; exact f.white⟩⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := legal_abs.mp hr
    have f : Free (a.put x) d (number r) := ⟨number_lt h1, h2, h3⟩
    rw [place_white _ _ h1 h2]
    exact ⟨no_white_five g m f, h _ f⟩

/-- Black threatens to complete a row on `h`, and White has answered somewhere else. -/
theorem four {b d w : Cells} {h r : Nat} (hw : w ∈ rows) (hh : Hole w b d h) (f : Free b d r) (ne : r ≠ h) :
    WinsWithin 1 (abs b (d.put r)) := by
  obtain ⟨l, h1, h2, h3⟩ := hh
  refine ⟨cellOf h, legal_abs.mpr ⟨onBoard_cellOf l, by rw [number_cellOf l]; exact h2, ?_⟩, .inl ?_⟩
  · rw [number_cellOf l, has_put' _ l f.lt, (h3 h l h1).1]; simpa using ne.symm
  · rw [place_black _ _ (onBoard_cellOf l), number_cellOf l]
    refine five_black hw fun i hi e => ?_
    rw [has_put' _ hi l]; simpa using (h3 i hi e).2

theorem Hole.free {b d w : Cells} {h : Nat} (hh : Hole w b d h) : Free b d h := ⟨hh.1, hh.2.2.1, (hh.2.2.2 h hh.1 hh.2.1).1⟩

/-- Two fours at once: White can stop only one of them. -/
theorem double {a d : Cells} {must x : Nat} (g : Good a d must) (m : Move a d must x) (e : holesAt x (a.put x) d = 254) :
    WinsWithin 2 (abs a d) := by
  rcases holesAt_found (a.put x) d m.lt with ⟨h, -⟩ | ⟨-, h1, h2, ne, ⟨w1, hw1, hh1⟩, w2, hw2, hh2⟩ | ⟨h, -⟩
  · omega
  · refine step g m ⟨h1, hh1.free⟩ fun r f => ?_
    by_cases q : r = h1
    · exact four hw2 hh2 f (by omega)
    · exact four hw1 hh1 f q
  · omega

/-- One four: White has to answer on its hole. -/
theorem single {a d : Cells} {must x n : Nat} (g : Good a d must) (m : Move a d must x) (e4 : holesAt x (a.put x) d ≠ 254)
    (e5 : holesAt x (a.put x) d ≠ 255) (hn : 1 ≤ n) :
    Free (a.put x) d (holesAt x (a.put x) d) ∧
    (WinsWithin n (abs (a.put x) (d.put (holesAt x (a.put x) d))) → WinsWithin (n + 1) (abs a d)) := by
  rcases holesAt_found (a.put x) d m.lt with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨w, hw, hh⟩, -⟩
  · exact absurd h e5
  · exact absurd h e4
  · refine ⟨hh.free, fun h => step g m ⟨_, hh.free⟩ fun r f => ?_⟩
    by_cases q : r = holesAt x (a.put x) d
    · exact q ▸ h
    · exact (four hw hh f q).mono hn

/-- After Black's move `x` and White's reply `r` the checker knows the same about the next round. -/
theorem Good.next {a d : Cells} {must x r : Nat} (g : Good a d must) (m : Move a d must x) (f : Free (a.put x) d r)
    (e : holesAt r (d.put r) (a.put x) ≠ 254) : Good (a.put x) (d.put r) (holesAt r (d.put r) (a.put x)) := by
  refine ⟨fun i hi h => ?_, fun w hw h => no_full_row g m f hw h, fun w hw h hh => ?_⟩
  · have ne : i ≠ r := by rintro rfl; rw [f.black] at h; cases h
    rw [has_put' _ hi f.lt]
    rcases has_put_true hi m.lt h with h | rfl
    · simp [g.apart i hi h, ne]
    · simp [m.white, ne]
  · cases e2 : w.has r with
    | true =>
      rcases holesAt_found (d.put r) (a.put x) f.lt with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨-, -, h2⟩
      · exact absurd hh (h2 w hw e2 h)
      · exact absurd h2 e
      · exact h2 w hw e2 h hh
    | false =>
      -- the threat does not come from the new stone: it was there before
      obtain ⟨l, h1, h2, h3⟩ := hh
      refine absurd (g.threat w hw h ⟨l, h1, (has_put_false l f.lt h2).1, fun i hi e3 => ⟨(has_put_false hi m.lt (h3 i hi e3).1).1, ?_⟩⟩)
        (m.off ⟨l, (h3 h l h1).1, (has_put_false l f.lt h2).1⟩)
      rcases (h3 i hi e3).2 with q | q
      · refine .inl ((has_put_true hi f.lt q).resolve_right ?_)
        rintro rfl; rw [e2] at e3; cases e3
      · exact .inr q

/-! ## The programs -/

theorem allowed_iff {n : Nat} {a d : Cells} {must x : Nat} : allowed n a d must x = true ↔ 1 < n ∧ Move a d must x := by
  unfold allowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.blt_eq]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

theorem replay_sound : ∀ (line : List Nat) {n : Nat} {a d : Cells} {must : Nat}, Good a d must → replay line n a d must = true →
    WinsWithin n (abs a d) := by
  intro line
  induction line with
  | nil => intro n a d must _ h; simp [replay] at h
  | cons x rest ih =>
    intro n a d must g h
    unfold replay at h
    split at h
    · rename_i al
      obtain ⟨hn, m⟩ := allowed_iff.mp al
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only at h
      split at h
      · rename_i e; exact (double g m (eq_of_beq e)).mono (by omega)
      · rename_i e4; split at h
        · cases h
        · rename_i e5; split at h
          · cases h
          · rename_i e6
            obtain ⟨f, win⟩ := single g m (fun q => e4 (by rw [q]; rfl)) (fun q => e5 (by rw [q]; rfl)) (n := n) (by omega)
            exact win (ih (g.next m f fun q => e6 (by rw [q]; rfl)) h)
    · cases h

/-- Everything that the checker remembers is won. -/
def Inv (st : State) : Prop := ∀ a d k, st.won[(a, d)]? = some k → WinsWithin k (abs a d)

theorem Inv.known {st : State} (i : Inv st) {n : Nat} {a d : Cells} (h : st.known n a d = true) : WinsWithin n (abs a d) := by
  unfold State.known at h
  split at h
  · rename_i k e; exact (i a d k e).mono (Nat.le_of_ble_eq_true h)
  · cases h

theorem Inv.add {st : State} (i : Inv st) {n : Nat} {a d : Cells} (h : WinsWithin n (abs a d)) : Inv (st.add n a d) := by
  intro a' d' k e
  simp only [State.add, Std.HashMap.getElem?_insert] at e
  split at e
  · rename_i q; cases eq_of_beq q; cases e; exact h
  · exact i a' d' k e

theorem use_sound {n : Nat} {b e : Cells} {mu : Nat} (g : Good b e mu) : ∀ (lines before r : List (List Nat)),
    use n b e mu before lines = some r → WinsWithin n (abs b e) := by
  intro lines
  induction lines with
  | nil => intro before r h; simp [use] at h
  | cons l rest ih =>
    intro before r h
    unfold use at h
    split at h
    · rename_i q; exact replay_sound l g q
    · exact ih _ _ h

/-- What we expect from the program that looks at the next round. -/
def Right (rec : Visitor) : Prop := ∀ n a d must st st', rec n a d must st = some st' → Good a d must → Inv st →
  WinsWithin n (abs a d) ∧ Inv st'

theorem reply_sound {rec : Visitor} (right : Right rec) {a d : Cells} {must x n : Nat} (g : Good a d must) (m : Move a d must x)
    {c : Nat} (f : Free (a.put x) d c) {l : List Cells} {lines lines' : List (List Nat)} {st st' : State} (i : Inv st)
    (h : reply rec n (a.put x) d c l lines st = some (lines', st')) : WinsWithin n (abs (a.put x) (d.put c)) ∧ Inv st' := by
  unfold reply at h; simp only at h
  split at h
  · rename_i k; cases h; exact ⟨i.known k, i⟩
  · split at h
    · cases h
    · rename_i e6
      have g2 := g.next m f fun q => e6 (by rw [q]; rfl)
      split at h
      · rename_i u; cases h; exact ⟨use_sound g2 _ _ _ u, i⟩
      · split at h
        · rename_i p; cases h; exact ⟨replay_sound _ g2 p, i⟩
        · split at h
          · rename_i v; cases h; exact right _ _ _ _ _ _ v g2 i
          · cases h

theorem replies_sound {rec : Visitor} (right : Right rec) {a d : Cells} {must x n : Nat} (g : Good a d must) (m : Move a d must x)
    {l : List Cells} : ∀ (cs : List Nat), (∀ c ∈ cs, c < 121) → ∀ {lines : List (List Nat)} {st st' : State}, Inv st →
    replies rec n (a.put x) d l cs lines st = some st' →
    Inv st' ∧ ∀ c ∈ cs, Free (a.put x) d c → WinsWithin n (abs (a.put x) (d.put c)) := by
  intro cs
  induction cs with
  | nil => intro _ lines st st' i h; simp [replies] at h; exact ⟨h ▸ i, by simp⟩
  | cons c cs ih =>
    intro small lines st st' i h
    have small' : ∀ c ∈ cs, c < 121 := fun q hq => small q (by simp [hq])
    unfold replies at h
    split at h
    · rename_i taken
      obtain ⟨i', w⟩ := ih small' i h
      refine ⟨i', fun q hq f => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [f.black, f.white] at taken
      · exact w q hq f
    · rename_i free
      split at h
      · rename_i lines1 st1 e
        have f : Free (a.put x) d c := by
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at free
          exact ⟨small c (by simp), free.1, free.2⟩
        obtain ⟨w1, i1⟩ := reply_sound right g m f i e
        obtain ⟨i', w⟩ := ih small' i1 h
        refine ⟨i', fun q hq f => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact w1
        · exact w q hq f
      · cases h

theorem round_sound (moves : ByteArray) {rec : Visitor} (right : Right rec) : Right (round moves rec) := by
  intro n a d must st st' h g i
  unfold round at h; simp only at h
  generalize (if h : st.next < moves.size then moves[st.next].toNat else 255) = x at h
  have i0 : Inv { st with next := st.next + 1 } := i
  generalize ({ st with next := st.next + 1 } : State) = st0 at h i0
  split at h
  · rename_i al
    obtain ⟨hn, m⟩ := allowed_iff.mp al
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    split at h
    · rename_i e4
      have w := (double g m (eq_of_beq e4)).mono (show 2 ≤ n + 1 by omega)
      cases h; exact ⟨w, i0.add w⟩
    · rename_i e4
      split at h
      · rename_i st1 e
        suffices q : WinsWithin (n + 1) (abs a d) ∧ Inv st1 by cases h; exact ⟨q.1, q.2.add q.1⟩
        split at e
        · split at e
          · cases e
          · rename_i full
            obtain ⟨i1, w⟩ := replies_sound right g m numbers (fun c hc => List.mem_range.mp hc) i0 e
            refine ⟨step g m ?_ fun r f => w r (List.mem_range.mpr f.lt) f, i1⟩
            simp only [List.all_eq_true, Bool.or_eq_true, Classical.not_forall, not_or, Bool.not_eq_true] at full
            obtain ⟨r, hr, h1, h2⟩ := full
            exact ⟨r, List.mem_range.mp hr, h1, h2⟩
        · rename_i e5
          obtain ⟨f, win⟩ := single g m (fun q => e4 (by rw [q]; rfl)) (fun q => e5 (by rw [q]; rfl)) (n := n) (by omega)
          split at e
          · rename_i st2 r
            cases e
            obtain ⟨w, i1⟩ := reply_sound right g m f i0 r
            exact ⟨win w, i1⟩
          · cases e
      · cases h
  · cases h

theorem visit_sound (moves : ByteArray) : ∀ f, Right (visit moves f)
  | 0 => fun _ _ _ _ _ _ h => by cases h
  | f + 1 => round_sound moves (visit_sound moves f)

theorem fine_good {a d : Cells} (h : fine a d = true) : Good a d 255 := by
  unfold fine at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i hi => (disjoint_iff _ _).mp h1 i (by omega), fun w hw q => ?_, fun w hw k hk => ?_⟩
  · have := h2 w hw
    rw [← Bool.not_eq_true, isEmpty_iff] at this
    refine this fun i hi => ?_
    rw [has_diff _ _ hi]
    cases e : w.has i with
    | false => rfl
    | true => simp [q i (row_lt hw hi e) e]
  · rcases holes_found d a rows (fun _ h => h) 255 (.inl rfl) with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd hk (h w hw k)
    · omega
    · omega

/-- **The checker is right.** If it accepts, Black, to move, can force five in a row with at most `n` more stones. -/
theorem accepts_sound {moves : String} {n : Nat} {a d : Cells} (h : accepts moves n a d = true) : WinsWithin n (abs a d) := by
  unfold accepts run at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨st, e⟩ := Option.isSome_iff_exists.mp h2
  have right : Right (visit moves.toUTF8 100) := visit_sound moves.toUTF8 100
  generalize visit moves.toUTF8 100 = program at e right
  exact (right n a d 255 _ st e (fine_good h1) fun a d k q => by simp at q).1

end Gomoku
