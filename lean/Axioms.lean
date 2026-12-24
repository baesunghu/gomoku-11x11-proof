/-
What the theorems of `Main.lean` and `Larger.lean` rest on, counted by Lean, because `#print axioms` gives a long list. The
build stops with an error if there is anything but
  * the three standard axioms of Lean and
  * for each of the 65 replies of White the statement "the compiled checker said yes" (that is what `native_decide` leaves).
-/
import Main
import Larger
import Lean.Elab.Command
open Lean

/-- `Gomoku.Lists.a1._native.native_decide.ax_1_1` is the checker's answer for the list a1. -/
def isAnswer : Name → Bool
  | .str (.str (.str (.str (.str (.str .anonymous "Gomoku") "Lists") _) "_native") "native_decide") "ax_1_1" => true
  | _ => false

run_cmd
  for name in [``Gomoku.first_player_wins_within, ``Gomoku.first_player_wins, ``Gomoku.first_player_has_a_winning_strategy,
      ``Gomoku.four_winning_first_moves, ``Gomoku.Larger.five_on_larger_boards] do
    let (answers, others) := (← collectAxioms name).toList.partition isAnswer
    let strange := others.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
    unless answers.length == 65 && strange.isEmpty do
      throwError "{name} rests on {answers.length} answers of the checker (there should be 65) and on {others}"
    logInfo m!"{name} rests on {others} and on the checker's answers for the 65 lists, nothing else"
