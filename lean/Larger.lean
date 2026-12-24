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

/-- `i` is the board that Black imagines on the square, `b` is the real one: what is empty in `i` is empty, what is black is
black. The white stones of `i` need not be there. -/
def Imagines (i b : Board) : Prop := ∀ c, OnBoard c → (i c = none → b c = none) ∧ (i c = some .black → b c = some .black)

theorem Imagines.black {i b : Board} (h : Imagines i b) (c : Cell) : Imagines (place i c .black) (place b c .black) := by
  intro d hd
  by_cases e : d = c
  · simp [place, e]
  · simpa [place, e] using h d hd

/-- `r` is where White has really played, `r'` is where Black pretends he has. -/
theorem Imagines.white {i b : Board} (h : Imagines i b) {r r' : Cell} (hr : b r = none) (e : r = r' ∨ ¬ Legal i r) :
    Imagines (place i r' .white) (place b r .white) := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  by_cases e1 : d = r'
  · simp [place, e1]
  · by_cases e2 : d = r
    · subst e2
      have e : ¬ Legal i d := e.resolve_left e1
      refine ⟨fun q => absurd ⟨hd, by simpa [place, e1] using q⟩ e, fun q => ?_⟩
      have := h2 (by simpa [place, e1] using q)
      rw [hr] at this; cases this
    · simpa [place, e1, e2] using h d hd

theorem carries_over {On : Cell → Prop} (square : ∀ c, OnBoard c → On c) :
    ∀ {n : Nat} {i b : Board}, Imagines i b → WinsWithin n i → GetsFive On n b
  | _ + 1, i, b, h, ⟨c, l, w⟩ => by
    have j := h.black c
    refine ⟨c, ⟨square c l.1, (h c l.1).1 l.2⟩, ?_⟩
    obtain ⟨a, d, hd, f⟩ | ⟨⟨r', l'⟩, w⟩ := w
    · exact .inl ⟨a, d, hd, fun k h1 h2 => ⟨square _ (f k h1 h2).1, (j _ (f k h1 h2).1).2 (f k h1 h2).2⟩⟩
    · refine .inr ⟨⟨r', square _ l'.1, (j _ l'.1).1 l'.2⟩, fun r hr => ?_⟩
      by_cases q : Legal (place i c .black) r
      · exact carries_over square (j.white hr.2 (.inl rfl)) (w r q).2
      · exact carries_over square (j.white hr.2 (.inr q)) (w r' l').2

/-- **THEOREM.** On every board that contains an 11 × 11 square Black can make five in a row with at most 39 stones if White
only defends. -/
theorem five_on_larger_boards (On : Cell → Prop) (square : ∀ c, OnBoard c → On c) : GetsFive On 39 empty :=
  carries_over square (fun _ _ => ⟨id, id⟩) first_player_wins_within

/-- For example on every board with at least 11 rows and 11 columns … -/
theorem five_on_rectangles (rows columns : Int) (h1 : 11 ≤ rows) (h2 : 11 ≤ columns) :
    GetsFive (fun c => 0 ≤ c.1 ∧ c.1 < rows ∧ 0 ≤ c.2 ∧ c.2 < columns) 39 empty :=
  five_on_larger_boards _ fun c h => by unfold OnBoard at h; omega

/-- … and on the endless board. -/
theorem five_on_the_endless_board : GetsFive (fun _ => True) 39 empty := five_on_larger_boards _ fun _ _ => trivial

end Gomoku.Larger
