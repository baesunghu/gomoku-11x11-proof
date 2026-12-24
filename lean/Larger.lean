/-
What the theorem says about larger boards.

In this file White only defends: five in a row of White do not end the game, only Black can win. For this game the theorem of
`Main.lean` carries over to every board that contains an 11 × 11 square: 12 × 12, 14 × 14, 19 × 19, boards of any other shape,
and the endless board. Black plays inside the square as `Main.lean` says. If White plays outside of it, or on a cell that Black
has already counted as white, Black pretends that White has taken an empty cell of the square instead.

In the ordinary game the argument fails, because stones outside the square can help White to a five of his own, or to a four
that Black has to answer. So nothing follows here for ordinary gomoku on 12 × 12 or 14 × 14.
-/
import Main
namespace Gomoku.Larger

/-- `On c`: the cell `c` belongs to the board. Any set of cells is allowed. -/
def Free (On : Cell → Prop) (b : Board) (c : Cell) : Prop := On c ∧ b c = none

def BlackFive (On : Cell → Prop) (b : Board) : Prop :=
  ∃ c d, d ∈ directions ∧ ∀ k : Int, 0 ≤ k → k < 5 → On (along c d k) ∧ b (along c d k) = some .black

/-- Black, to move on the board `b`, can make five in a row with at most `n` more stones of his own, whatever White does. This
is `WinsWithin` of `Game.lean` without the condition that White has no five. -/
def GetsFive (On : Cell → Prop) : Nat → Board → Prop
  | 0, _ => False
  | n + 1, b => ∃ c, Free On b c ∧
      (BlackFive On (place b c .black) ∨
        (∃ r, Free On (place b c .black) r) ∧
        ∀ r, Free On (place b c .black) r → GetsFive On n (place (place b c .black) r .white))

/-- The cell `c` of the 11 × 11 square whose corner is the cell `s` of the larger board. -/
def at_ (s c : Cell) : Cell := (s.1 + c.1, s.2 + c.2)
def back (s r : Cell) : Cell := (r.1 - s.1, r.2 - s.2)

theorem at_back (s r : Cell) : at_ s (back s r) = r := by ext <;> simp only [at_, back] <;> omega
theorem at_inj {s c d : Cell} : at_ s c = at_ s d ↔ c = d := by
  constructor
  · intro h; simp only [at_, Prod.mk.injEq] at h; ext <;> omega
  · rintro rfl; rfl
theorem along_at (s c d : Cell) (k : Int) : along (at_ s c) d k = at_ s (along c d k) := by
  ext <;> simp only [along, at_] <;> omega

/-- `i` is the board that Black imagines on the square, `b` is the real one: what is empty in `i` is empty, what is black is
black. The white stones of `i` need not be there. -/
def Imagines (s : Cell) (i b : Board) : Prop :=
  ∀ c, OnBoard c → (i c = none → b (at_ s c) = none) ∧ (i c = some .black → b (at_ s c) = some .black)

theorem Imagines.black {s : Cell} {i b : Board} (h : Imagines s i b) (c : Cell) :
    Imagines s (place i c .black) (place b (at_ s c) .black) := by
  intro d hd
  by_cases e : d = c
  · simp [place, e]
  · simpa [place, e, at_inj] using h d hd

/-- White has really played `r`. Black pretends that he has played `r'` on the square: `r` itself if it is an empty cell of the
imagined board, and any empty cell of it otherwise. -/
theorem Imagines.white {s : Cell} {i b : Board} (h : Imagines s i b) {r r' : Cell} (hr : b r = none)
    (e : r' = back s r ∨ ¬ Legal i (back s r)) : Imagines s (place i r' .white) (place b r .white) := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  by_cases e1 : d = r'
  · simp [place, e1]
  · by_cases e2 : at_ s d = r
    · have e3 : back s r = d := at_inj.mp ((at_back s r).trans e2.symm)
      have e : ¬ Legal i d := e3 ▸ e.resolve_left fun q => e1 (q.trans e3).symm
      refine ⟨fun q => absurd ⟨hd, by simpa [place, e1] using q⟩ e, fun q => ?_⟩
      have := h2 (by simpa [place, e1] using q)
      rw [e2, hr] at this; cases this
    · simpa [place, e1, e2] using h d hd

theorem carries_over {On : Cell → Prop} {s : Cell} (square : ∀ c, OnBoard c → On (at_ s c)) :
    ∀ {n : Nat} {i b : Board}, Imagines s i b → WinsWithin n i → GetsFive On n b
  | _ + 1, i, b, h, ⟨c, l, w⟩ => by
    have j := h.black c
    refine ⟨at_ s c, ⟨square c l.1, (h c l.1).1 l.2⟩, ?_⟩
    obtain ⟨a, d, hd, f⟩ | ⟨⟨r', l'⟩, w⟩ := w
    · refine .inl ⟨at_ s a, d, hd, fun k h1 h2 => ?_⟩
      rw [along_at]
      exact ⟨square _ (f k h1 h2).1, (j _ (f k h1 h2).1).2 (f k h1 h2).2⟩
    · refine .inr ⟨⟨at_ s r', square _ l'.1, (j _ l'.1).1 l'.2⟩, fun r hr => ?_⟩
      by_cases q : Legal (place i c .black) (back s r)
      · exact carries_over square (j.white hr.2 (.inl rfl)) (w _ q).2
      · exact carries_over square (j.white hr.2 (.inr q)) (w r' l').2

/-- **THEOREM.** If White only defends, Black can make five in a row with at most 39 stones on every board that contains an
11 × 11 square, wherever the square lies (`s` is its corner). -/
theorem five_on_larger_boards (On : Cell → Prop) (s : Cell) (square : ∀ c, OnBoard c → On (s.1 + c.1, s.2 + c.2)) :
    GetsFive On 39 empty :=
  carries_over (s := s) square (fun _ _ => ⟨fun _ => rfl, fun h => by cases h⟩) first_player_wins_within

/-- For example on every board with at least 11 rows and 11 columns … -/
theorem five_on_rectangles (rows columns : Int) (h1 : 11 ≤ rows) (h2 : 11 ≤ columns) :
    GetsFive (fun c => 0 ≤ c.1 ∧ c.1 < rows ∧ 0 ≤ c.2 ∧ c.2 < columns) 39 empty :=
  five_on_larger_boards _ (0, 0) fun c h => by unfold OnBoard at h; simp only; omega

/-- … and on the endless board. -/
theorem five_on_the_endless_board : GetsFive (fun _ => True) 39 empty := five_on_larger_boards _ (0, 0) fun _ _ => trivial

end Gomoku.Larger
