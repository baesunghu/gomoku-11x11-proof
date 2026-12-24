/-
Turning or mirroring the board does not change who wins, so the checker has to look only at one of two replies that are
mirror images of each other.
-/
import Gomoku.Game
namespace Gomoku

/-- A map of the board onto itself that is its own inverse and maps rows of five to rows of five. -/
structure Turn (t : Cell → Cell) : Prop where
  inv : ∀ c, t (t c) = c
  board : ∀ c, OnBoard c → OnBoard (t c)
  rows : ∀ c d, d ∈ directions → (∀ k : Int, 0 ≤ k → k < 5 → OnBoard (along c d k)) →
    ∃ c' d', d' ∈ directions ∧ ∀ k : Int, 0 ≤ k → k < 5 → ∃ j : Int, 0 ≤ j ∧ j < 5 ∧ along c' d' k = t (along c d j)

def turned (t : Cell → Cell) (b : Board) : Board := fun c => b (t c)

namespace Turn
variable {t : Cell → Cell} (h : Turn t)
include h

theorem twice (b : Board) : turned t (turned t b) = b := by funext c; simp [turned, h.inv]

theorem place (b : Board) (c : Cell) (x : Color) : place (turned t b) (t c) x = turned t (place b c x) := by
  funext d; unfold turned Gomoku.place
  by_cases e : d = t c
  · subst e; simp [h.inv]
  · have : t d ≠ c := fun q => e (by rw [← q, h.inv])
    simp [e, this]

theorem legal {b : Board} {c : Cell} (l : Legal b c) : Legal (turned t b) (t c) :=
  ⟨h.board c l.1, by unfold turned; rw [h.inv]; exact l.2⟩

theorem five {b : Board} {x : Color} : Five b x → Five (turned t b) x := by
  rintro ⟨c, d, hd, f⟩
  obtain ⟨c', d', hd', r⟩ := h.rows c d hd fun k h1 h2 => (f k h1 h2).1
  refine ⟨c', d', hd', fun k h1 h2 => ?_⟩
  obtain ⟨j, j1, j2, e⟩ := r k h1 h2
  rw [e]; exact ⟨h.board _ (f j j1 j2).1, by unfold turned; rw [h.inv]; exact (f j j1 j2).2⟩

theorem wins {n : Nat} : ∀ {b : Board}, WinsWithin n b → WinsWithin n (turned t b) := by
  induction n with
  | zero => intro b w; exact w
  | succ n ih =>
    rintro b ⟨c, l, w⟩
    refine ⟨t c, h.legal l, ?_⟩
    rw [h.place]
    refine w.imp h.five fun ⟨⟨r, hr⟩, w⟩ => ⟨⟨t r, h.legal hr⟩, fun r hr => ?_⟩
    have hr' := h.legal hr; rw [h.twice] at hr'
    have e := h.place (Gomoku.place b c .black) (t r) .white; rw [h.inv] at e
    rw [e]
    exact ⟨fun f => (w _ hr').1 (by have := h.five f; rwa [h.twice] at this), ih (w _ hr').2⟩

end Turn

/-- Left and right exchanged. -/
def mirror (c : Cell) : Cell := (c.1, 10 - c.2)
/-- Rows and columns exchanged. -/
def swap (c : Cell) : Cell := (c.2, c.1)

theorem turn_mirror : Turn mirror where
  inv c := by unfold mirror; ext <;> simp only; omega
  board c h := by unfold OnBoard mirror at *; simp only; omega
  rows c d hd _ := by
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    unfold along mirror
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨(c.1, 10 - (c.2 + 4)), (0, 1), by decide, fun k _ _ => ⟨4 - k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.1, 10 - c.2), (1, 0), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.1, 10 - c.2), (1, -1), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.1, 10 - c.2), (1, 1), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩

theorem turn_swap : Turn swap where
  inv _ := rfl
  board c h := by unfold OnBoard swap at *; simp only; omega
  rows c d hd _ := by
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    unfold along swap
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨(c.2, c.1), (1, 0), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.2, c.1), (0, 1), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.2, c.1), (1, 1), by decide, fun k _ _ => ⟨k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩
    · exact ⟨(c.2 - 4, c.1 + 4), (1, -1), by decide, fun k _ _ => ⟨4 - k, by omega, by omega, by ext <;> simp only <;> omega⟩⟩

/-- Turning the board after the moves of a list is the same as turning each move. -/
theorem Turn.play {t : Cell → Cell} (h : Turn t) : ∀ (x : Color) (l : List Cell) (b : Board), play x (turned t b) (l.map t) = turned t (play x b l)
  | _, [], _ => by cases ‹Color› <;> rfl
  | .black, c :: l, b => by simp only [List.map_cons, Gomoku.play, h.place]; exact h.play _ l _
  | .white, c :: l, b => by simp only [List.map_cons, Gomoku.play, h.place]; exact h.play _ l _

theorem Turn.after {t : Cell → Cell} (h : Turn t) (l : List Cell) : after (l.map t) = turned t (after l) := h.play .black l empty

/-- Mirrored or turned positions have the same value. -/
theorem Turn.wins_after {t : Cell → Cell} (h : Turn t) {n : Nat} {l : List Cell} (w : WinsWithin n (Gomoku.after l)) :
    WinsWithin n (Gomoku.after (l.map t)) := by rw [h.after]; exact h.wins w

end Gomoku
