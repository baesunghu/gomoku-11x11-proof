/-
THE RESULT: on the 11 × 11 board the first player wins freestyle gomoku, with at most 39 stones of his own.

What the words mean is written in `Gomoku/Game.lean`: the rules, `BlackWins`, `WinsWithin`, `after`, `Winning`. Cells are
(row, column) from 0 to 10. Black's first move is f5 = (4, 5), one cell beside the centre f6 = (5, 5).
-/
import Gomoku
import Lists
namespace Gomoku

/-- After 1.f5 Black can force a win against every legal reply. -/
theorem black_wins_after_f5 (r : Cell) (h : Legal (after [f5]) r) : WinsWithin 38 (after [f5, r]) :=
  all_replies (fun i h1 h2 h3 => Lists.all i (by revert i; decide)) r h

/-- By symmetry the other three cells beside the centre are winning first moves as well: e6, g6 and f7. -/
theorem four_winning_first_moves : ∀ f ∈ [f5, (5, 4), (5, 6), (6, 5)], WinsWith 38 f := by
  have f5 : WinsWith 38 f5 := black_wins_after_f5
  have e6 : WinsWith 38 (5, 4) := turn_swap.first f5
  have g6 : WinsWith 38 (5, 6) := turn_mirror.first e6
  have f7 : WinsWith 38 (6, 5) := turn_swap.first g6
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl)
  · exact f5
  · exact e6
  · exact g6
  · exact f7

/-- **THEOREM.** From the empty board Black, who moves first, can force a win. He needs at most 39 stones: the game is over
with the 77th stone on the board at the latest. -/
theorem first_player_wins_within : WinsWithin 39 empty := first_move black_wins_after_f5

/-- The same without the number. -/
theorem first_player_wins : BlackWins empty := .of_within first_player_wins_within

/-- The same with an explicit strategy. -/
theorem first_player_has_a_winning_strategy : ∃ s, Winning s empty := first_player_wins.strategy

end Gomoku

#print axioms Gomoku.first_player_wins_within
#print axioms Gomoku.first_player_wins
#print axioms Gomoku.first_player_has_a_winning_strategy
#print axioms Gomoku.four_winning_first_moves
