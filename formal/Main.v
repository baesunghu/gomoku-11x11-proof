(* THE RESULT: on the 11 x 11 board the first player wins freestyle gomoku, with at most 39 stones of his own.

   What the words mean is written in Game.v: the rules, black_wins, wins_within, after, winning_strategy.
   (holds in the last theorem is explained at the beginning of Value.v.)
   Cells are (row, column) from 0 to 10. Black's first move is f5 = (4, 5), one cell beside the centre f6 = (5, 5). *)
From Coq Require Import ZArith List Bool Lia.
Require Import Game Value Symmetry.
Require Won_f5_a1 Won_f5_a2 Won_f5_a3 Won_f5_a4 Won_f5_a5 Won_f5_a6 Won_f5_a7 Won_f5_a8 Won_f5_a9 Won_f5_a10 Won_f5_a11
        Won_f5_b1 Won_f5_b2 Won_f5_b3 Won_f5_b4 Won_f5_b5 Won_f5_b6 Won_f5_b7 Won_f5_b8 Won_f5_b9 Won_f5_b10 Won_f5_b11
        Won_f5_c1 Won_f5_c2 Won_f5_c3 Won_f5_c4 Won_f5_c5 Won_f5_c6 Won_f5_c7 Won_f5_c8 Won_f5_c9 Won_f5_c10 Won_f5_c11
        Won_f5_d1 Won_f5_d2 Won_f5_d3 Won_f5_d4 Won_f5_d5 Won_f5_d6 Won_f5_d7 Won_f5_d8 Won_f5_d9 Won_f5_d10 Won_f5_d11
        Won_f5_e1 Won_f5_e2 Won_f5_e3 Won_f5_e4 Won_f5_e5 Won_f5_e6 Won_f5_e7 Won_f5_e8 Won_f5_e9 Won_f5_e10 Won_f5_e11
        Won_f5_f1 Won_f5_f2 Won_f5_f3 Won_f5_f4 Won_f5_f6 Won_f5_f7 Won_f5_f8 Won_f5_f9 Won_f5_f10 Won_f5_f11.
Import ListNotations.
Open Scope Z_scope.

(* White's replies to 1.f5 for which Coq has run the checker, the columns a to f. All others are mirror images of these. *)
Definition proven : list cell :=
  [(0, 0); (1, 0); (2, 0); (3, 0); (4, 0); (5, 0); (6, 0); (7, 0); (8, 0); (9, 0); (10, 0);
   (0, 1); (1, 1); (2, 1); (3, 1); (4, 1); (5, 1); (6, 1); (7, 1); (8, 1); (9, 1); (10, 1);
   (0, 2); (1, 2); (2, 2); (3, 2); (4, 2); (5, 2); (6, 2); (7, 2); (8, 2); (9, 2); (10, 2);
   (0, 3); (1, 3); (2, 3); (3, 3); (4, 3); (5, 3); (6, 3); (7, 3); (8, 3); (9, 3); (10, 3);
   (0, 4); (1, 4); (2, 4); (3, 4); (4, 4); (5, 4); (6, 4); (7, 4); (8, 4); (9, 4); (10, 4);
   (0, 5); (1, 5); (2, 5); (3, 5); (5, 5); (6, 5); (7, 5); (8, 5); (9, 5); (10, 5)].
(* After each of them Black needs at most 38 more stones, mostly fewer: the number for each reply is in moves/stones.txt. *)
Lemma up_to k b : wins_within k b -> Nat.leb k 38 = true -> wins_within 38 b.
Proof. intros W K. apply (within_more k); [now apply Nat.leb_le | exact W]. Qed.
Lemma proven_within : forall r, In r proven -> wins_within 38 (after [(4, 5); r]).
Proof.
  apply Forall_forall. unfold proven. repeat apply Forall_cons; [.. | apply Forall_nil].
  - exact (up_to _ _ Won_f5_a1.won_within eq_refl). - exact (up_to _ _ Won_f5_a2.won_within eq_refl). - exact (up_to _ _ Won_f5_a3.won_within eq_refl). - exact (up_to _ _ Won_f5_a4.won_within eq_refl). - exact (up_to _ _ Won_f5_a5.won_within eq_refl). - exact (up_to _ _ Won_f5_a6.won_within eq_refl). - exact (up_to _ _ Won_f5_a7.won_within eq_refl). - exact (up_to _ _ Won_f5_a8.won_within eq_refl). - exact (up_to _ _ Won_f5_a9.won_within eq_refl). - exact (up_to _ _ Won_f5_a10.won_within eq_refl). - exact (up_to _ _ Won_f5_a11.won_within eq_refl).
  - exact (up_to _ _ Won_f5_b1.won_within eq_refl). - exact (up_to _ _ Won_f5_b2.won_within eq_refl). - exact (up_to _ _ Won_f5_b3.won_within eq_refl). - exact (up_to _ _ Won_f5_b4.won_within eq_refl). - exact (up_to _ _ Won_f5_b5.won_within eq_refl). - exact (up_to _ _ Won_f5_b6.won_within eq_refl). - exact (up_to _ _ Won_f5_b7.won_within eq_refl). - exact (up_to _ _ Won_f5_b8.won_within eq_refl). - exact (up_to _ _ Won_f5_b9.won_within eq_refl). - exact (up_to _ _ Won_f5_b10.won_within eq_refl). - exact (up_to _ _ Won_f5_b11.won_within eq_refl).
  - exact (up_to _ _ Won_f5_c1.won_within eq_refl). - exact (up_to _ _ Won_f5_c2.won_within eq_refl). - exact (up_to _ _ Won_f5_c3.won_within eq_refl). - exact (up_to _ _ Won_f5_c4.won_within eq_refl). - exact (up_to _ _ Won_f5_c5.won_within eq_refl). - exact (up_to _ _ Won_f5_c6.won_within eq_refl). - exact (up_to _ _ Won_f5_c7.won_within eq_refl). - exact (up_to _ _ Won_f5_c8.won_within eq_refl). - exact (up_to _ _ Won_f5_c9.won_within eq_refl). - exact (up_to _ _ Won_f5_c10.won_within eq_refl). - exact (up_to _ _ Won_f5_c11.won_within eq_refl).
  - exact (up_to _ _ Won_f5_d1.won_within eq_refl). - exact (up_to _ _ Won_f5_d2.won_within eq_refl). - exact (up_to _ _ Won_f5_d3.won_within eq_refl). - exact (up_to _ _ Won_f5_d4.won_within eq_refl). - exact (up_to _ _ Won_f5_d5.won_within eq_refl). - exact (up_to _ _ Won_f5_d6.won_within eq_refl). - exact (up_to _ _ Won_f5_d7.won_within eq_refl). - exact (up_to _ _ Won_f5_d8.won_within eq_refl). - exact (up_to _ _ Won_f5_d9.won_within eq_refl). - exact (up_to _ _ Won_f5_d10.won_within eq_refl). - exact (up_to _ _ Won_f5_d11.won_within eq_refl).
  - exact (up_to _ _ Won_f5_e1.won_within eq_refl). - exact (up_to _ _ Won_f5_e2.won_within eq_refl). - exact (up_to _ _ Won_f5_e3.won_within eq_refl). - exact (up_to _ _ Won_f5_e4.won_within eq_refl). - exact (up_to _ _ Won_f5_e5.won_within eq_refl). - exact (up_to _ _ Won_f5_e6.won_within eq_refl). - exact (up_to _ _ Won_f5_e7.won_within eq_refl). - exact (up_to _ _ Won_f5_e8.won_within eq_refl). - exact (up_to _ _ Won_f5_e9.won_within eq_refl). - exact (up_to _ _ Won_f5_e10.won_within eq_refl). - exact (up_to _ _ Won_f5_e11.won_within eq_refl).
  - exact (up_to _ _ Won_f5_f1.won_within eq_refl). - exact (up_to _ _ Won_f5_f2.won_within eq_refl). - exact (up_to _ _ Won_f5_f3.won_within eq_refl). - exact (up_to _ _ Won_f5_f4.won_within eq_refl). - exact (up_to _ _ Won_f5_f6.won_within eq_refl). - exact (up_to _ _ Won_f5_f7.won_within eq_refl). - exact (up_to _ _ Won_f5_f8.won_within eq_refl). - exact (up_to _ _ Won_f5_f9.won_within eq_refl). - exact (up_to _ _ Won_f5_f10.won_within eq_refl). - exact (up_to _ _ Won_f5_f11.won_within eq_refl).
Qed.

(* After 1.f5 Black can force a win against every legal reply. *)
Theorem black_wins_after_f5 r : legal (after [(4, 5)]) r -> wins_within 38 (after [(4, 5); r]).
Proof.
  intros L. apply (covered_by (wins_within 38) (4, 5) both proven (fun _ => false)).
  - intros w. exact (both_within 38 4 w).
  - vm_compute. reflexivity.
  - exact proven_within.
  - exact L.
  - reflexivity.
Qed.

(* By symmetry the other three cells beside the centre are winning first moves as well: e6 = (5, 4), g6 = (5, 6) and f7 = (6, 5). *)
Theorem four_winning_first_moves f r :
  In f [(4, 5); (5, 4); (5, 6); (6, 5)] -> legal (after [f]) r -> wins_within 38 (after [f; r]).
Proof.
  assert (F5 : wins_with 38 (4, 5)) by exact black_wins_after_f5.
  pose proof (wins_with_swap _ _ F5) as E6. pose proof (wins_with_mirror _ _ E6) as G6. pose proof (wins_with_swap _ _ G6) as F7.
  intros I. revert r. destruct I as [<- | [<- | [<- | [<- | []]]]]; [exact F5 | exact E6 | exact G6 | exact F7].
Qed.

(* THEOREM. From the empty board Black, who moves first, can force a win. He needs at most 39 stones: the game is over with
   the 77th stone on the board at the latest. *)
Theorem first_player_wins_within : wins_within 39 empty_board.
Proof. apply (first_move 38 (4, 5)); [split; [unfold on_board, size; cbn; lia | reflexivity] | exact black_wins_after_f5]. Qed.

(* The same without the number. *)
Theorem first_player_wins : black_wins empty_board.
Proof. exact (within_wins _ _ first_player_wins_within). Qed.

(* The same with an explicit strategy. *)
Theorem first_player_has_a_winning_strategy : exists s, winning_strategy s empty_board.
Proof. exact (black_wins_strategy _ first_player_wins). Qed.

(* In particular White cannot force a draw. *)
Theorem second_player_cannot_hold : ~ holds White empty_board.
Proof. destruct (win_or_draw empty_board) as [[_ H] | [_ H]]; [exact H | destruct (H first_player_wins)]. Qed.

Print Assumptions first_player_wins_within.
Print Assumptions four_winning_first_moves.
Print Assumptions first_player_wins.
Print Assumptions first_player_has_a_winning_strategy.
Print Assumptions second_player_cannot_hold.
