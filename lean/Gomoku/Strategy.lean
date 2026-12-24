/-
"Black can force a win" said in three ways, and the proof that they mean the same: `BlackWins` (move by move), `WinsWithin n`
for some number of stones, and an explicit winning strategy.
-/
import Gomoku.Game
namespace Gomoku

/-- Finitely many bounds have a common one. -/
theorem bounded {P : Nat → Nat → Prop} (mono : ∀ i n m, n ≤ m → P i n → P i m) :
    ∀ k, (∀ i, i < k → ∃ n, P i n) → ∃ n, ∀ i, i < k → P i n
  | 0, _ => ⟨0, fun _ h => by omega⟩
  | k + 1, h => by
    obtain ⟨n, hn⟩ := bounded mono k fun i hi => h i (by omega)
    obtain ⟨m, hm⟩ := h k (by omega)
    refine ⟨max n m, fun i hi => ?_⟩
    by_cases e : i = k
    · subst e; exact mono _ m _ (Nat.le_max_right ..) hm
    · exact mono _ n _ (Nat.le_max_left ..) (hn i (by omega))

/-- White has only finitely many replies, so a forced win is a win with a limited number of stones. -/
theorem BlackWins.within {b : Board} (h : BlackWins b) : ∃ n, WinsWithin n b := by
  induction h with
  | now c l f => exact ⟨1, c, l, .inl f⟩
  | @later b c l e no _ ih =>
    let cell (i : Nat) : Cell := ((i / 11 : Nat), (i % 11 : Nat))
    obtain ⟨n, hn⟩ := bounded (P := fun i n => Legal (place b c .black) (cell i) → WinsWithin n (place (place b c .black) (cell i) .white))
      (fun _ _ _ le p q => (p q).mono le) 121 fun i _ => by
        by_cases q : Legal (place b c .black) (cell i)
        · obtain ⟨n, hn⟩ := ih _ q; exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun p => absurd p q⟩
    refine ⟨n + 1, c, l, .inr ⟨e, fun r hr => ⟨no r hr, ?_⟩⟩⟩
    obtain ⟨h1, h2, h3, h4⟩ := hr.1
    have e : cell (11 * r.1 + r.2).toNat = r := by ext <;> simp only [cell] <;> omega
    rw [← e]; exact hn _ (by omega) (e.symm ▸ hr)

theorem blackWins_iff_within {b : Board} : BlackWins b ↔ ∃ n, WinsWithin n b := ⟨fun h => h.within, fun ⟨_, h⟩ => .of_within h⟩

theorem first_succ (w : Nat → Cell) (n : Nat) : first w (n + 1) = w 0 :: first (fun k => w (k + 1)) n := by
  simp [first, List.range_succ_eq_map, List.map_map, Function.comp_def]

/-- If Black can force a win, he has a winning strategy. -/
theorem BlackWins.strategy {b : Board} (h : BlackWins b) : ∃ s, Winning s b := by
  induction h with
  | now c l f => exact ⟨fun _ => c, fun w => ⟨0, fun m hm => by omega, fun _ => ⟨l, f⟩⟩⟩
  | @later b c l e no _ ih =>
    have ih (r : Cell) : ∃ s, Legal (place b c .black) r → Winning s (place (place b c .black) r .white) := by
      by_cases q : Legal (place b c .black) r
      · obtain ⟨s, hs⟩ := ih r q; exact ⟨s, fun _ => hs⟩
      · exact ⟨fun _ => c, fun p => absurd p q⟩
    obtain ⟨S, hS⟩ := Classical.axiomOfChoice ih
    refine ⟨fun | [] => c | r :: rest => S r rest, fun w => ?_⟩
    by_cases q : Legal (place b c .black) (w 0)
    · obtain ⟨n, h1, h2⟩ := hS _ q fun k => w (k + 1)
      refine ⟨n + 1, fun m hm p => ?_, fun p => ?_⟩
      · cases m with
        | zero => exact ⟨l, e, no⟩
        | succ m => rw [first_succ] at p ⊢; exact h1 m (by omega) p.2
      · rw [first_succ] at p ⊢; exact h2 p.2
    · refine ⟨1, fun m hm _ => ?_, fun p => absurd p.1 q⟩
      obtain rfl : m = 0 := by omega
      exact ⟨l, e, no⟩

/-- White's reply that saves him, if there is one. -/
noncomputable def escape (s : Strategy) (b : Board) : Cell :=
  open Classical in
  if h : ∃ r, Legal (place b (s []) .black) r ∧ ¬ BlackWins (place (place b (s []) .black) r .white) then choose h else (0, 0)

/-- White's replies when he always uses `escape`. -/
noncomputable def flee : Strategy → Board → Nat → Cell
  | s, b, 0 => escape s b
  | s, b, n + 1 => flee (fun more => s (escape s b :: more)) (place (place b (s []) .black) (escape s b) .white) n

theorem flee_works : ∀ (n : Nat) {s : Strategy} {b : Board}, ¬ BlackWins b →
    (∀ m, m < n → Playable s b (first (flee s b) m) → GoesOn s b (first (flee s b) m)) →
    ¬ (Playable s b (first (flee s b) n) → Finishes s b (first (flee s b) n))
  | 0, s, b, no, _, h => no (.now _ (h trivial).1 (h trivial).2)
  | n + 1, s, b, no, before, h => by
    obtain ⟨l, e, five⟩ := before 0 (by omega) trivial
    have some : ∃ r, Legal (place b (s []) .black) r ∧ ¬ BlackWins (place (place b (s []) .black) r .white) :=
      Classical.byContradiction fun q => no (.later _ l e five fun r hr => Classical.byContradiction fun k => q ⟨r, hr, k⟩)
    have good : Legal (place b (s []) .black) (escape s b) ∧ ¬ BlackWins (place (place b (s []) .black) (escape s b) .white) := by
      unfold escape; rw [dite_eq_left some]; exact Classical.choose_spec some
    refine flee_works n (s := fun more => s (escape s b :: more)) good.2 (fun m hm p => ?_) fun p => ?_
    · have := before (m + 1) (by omega); rw [first_succ] at this; exact this ⟨good.1, p⟩
    · rw [first_succ] at h; exact h ⟨good.1, p⟩

/-- **The definitions agree**: Black can force a win exactly when he has a winning strategy. -/
theorem blackWins_iff_strategy {b : Board} : BlackWins b ↔ ∃ s, Winning s b := by
  refine ⟨fun h => h.strategy, fun ⟨s, h⟩ => Classical.byContradiction fun no => ?_⟩
  obtain ⟨n, h1, h2⟩ := h (flee s b)
  exact flee_works n no h1 h2

end Gomoku
