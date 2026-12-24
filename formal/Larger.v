(* What the theorem says about larger boards.

   In this file White only defends: five in a row of White do not end the game, only Black can win. For this game the
   theorem of Main.v carries over to every board that contains an 11 x 11 square: 12 x 12, 14 x 14, 19 x 19, boards of any
   other shape, and the endless board. Black plays inside the square as Main.v says. If White plays outside of it, or on a
   cell that Black has already counted as white, Black pretends that White has taken an empty cell of the square instead.

   In the ordinary game the argument fails, because stones outside the square can help White to a five of his own, or to
   a four that Black has to answer. So nothing follows here for ordinary gomoku on 12 x 12 or 14 x 14. *)
From Coq Require Import ZArith List Bool Lia.
Require Import Game Main.
Import ListNotations.
Open Scope Z_scope.

Section Larger.
Variable on : cell -> Prop.                                       (* the cells of the board: any set of cells *)

Definition free (b : board) (c : cell) : Prop := on c /\ b c = None.
Definition black_five (b : board) : Prop :=
  exists c d, In d directions /\ forall k, 0 <= k < 5 -> on (along c d k) /\ b (along c d k) = Some Black.

(* Black, to move on board b, can make five in a row with at most n more stones of his own, whatever White does. This is
   wins_within of Game.v without the condition that White has no five. *)
Fixpoint gets_five (n : nat) (b : board) : Prop :=
  match n with
  | O => False
  | S n => exists c, free b c /\
      (black_five (place b c Black) \/
       (exists r, free (place b c Black) r) /\
       forall r, free (place b c Black) r -> gets_five n (place (place b c Black) r White))
  end.

(* The board contains an 11 x 11 square. Its corner may be any cell s; "at_ c" is the cell c of the square. *)
Variable s : cell.
Definition at_ (c : cell) : cell := (fst s + fst c, snd s + snd c).
Hypothesis square : forall c, on_board c -> on (at_ c).

Definition back (r : cell) : cell := (fst r - fst s, snd r - snd s).
Lemma at_back r : at_ (back r) = r.
Proof. destruct r. unfold at_, back; cbn. f_equal; lia. Qed.
Lemma same_at c d : same (at_ c) (at_ d) = same c d.
Proof.
  destruct (same c d) eqn:E; [apply same_spec in E; subst; apply same_refl |]. apply same_false in E. apply same_false.
  intros H. apply E. destruct c, d. unfold at_ in H; cbn in H. injection H as H1 H2. f_equal; lia.
Qed.
Lemma along_at c d k : along (at_ c) d k = at_ (along c d k).
Proof. unfold along, at_; cbn. f_equal; lia. Qed.

(* i is the board that Black imagines on the square, b is the real one: what is empty in i is empty, what is black is black.
   The white stones of i need not be there. *)
Definition imagines (i b : board) : Prop :=
  forall c, on_board c -> (i c = None -> b (at_ c) = None) /\ (i c = Some Black -> b (at_ c) = Some Black).

Lemma imagines_black i b c : imagines i b -> imagines (place i c Black) (place b (at_ c) Black).
Proof. intros I d D. unfold place. rewrite same_at. destruct (same c d); [split; congruence | exact (I d D)]. Qed.
(* White has really played r. Black pretends that he has played r' on the square: r itself if it is an empty cell of the
   imagined board, and any empty cell of it otherwise. *)
Lemma imagines_white i b r r' : imagines i b -> b r = None -> r' = back r \/ ~ legal i (back r) ->
  imagines (place i r' White) (place b r White).
Proof.
  intros I R E d D. unfold place. destruct (I d D) as [I1 I2]. destruct (same r' d) eqn:E1; [split; congruence |].
  destruct (same r (at_ d)) eqn:E2; [| split; assumption]. rewrite <- (at_back r), same_at in E2. apply same_spec in E2. subst d.
  apply same_false in E1. destruct E as [E | E]; [congruence |]. rewrite at_back in I2.
  split; intros H; [destruct E; split; assumption | rewrite (I2 H) in R; discriminate].
Qed.

Lemma carries_over n : forall i b, imagines i b -> wins_within n i -> gets_five n b.
Proof.
  induction n as [| n IH]; intros i b I W; [destruct W |]. destruct W as (c & [C1 C2] & W). pose proof (imagines_black i b c I) as J.
  exists (at_ c). split; [split; [exact (square c C1) | exact (proj1 (I c C1) C2)] |]. destruct W as [(a & d & D & F) | [[r0 R0] W]].
  - left. exists (at_ a), d. split; [exact D |]. intros k K. rewrite along_at. destruct (F k K) as [F1 F2].
    split; [exact (square _ F1) | exact (proj2 (J _ F1) F2)].
  - right. split; [exists (at_ r0); split; [exact (square _ (proj1 R0)) | exact (proj1 (J _ (proj1 R0)) (proj2 R0))] |]. intros r [_ R].
    destruct (legal_dec (place i c Black) (back r)) as [L | L].
    + apply (IH (place (place i c Black) (back r) White)); [apply imagines_white; auto | exact (proj2 (W _ L))].
    + apply (IH (place (place i c Black) r0 White)); [apply imagines_white; auto | exact (proj2 (W r0 R0))].
Qed.
End Larger.

(* THEOREM. If White only defends, Black can make five in a row with at most 39 stones on every board that contains an 11 x 11
   square, wherever the square lies (s is its corner). *)
Theorem five_on_larger_boards (on : cell -> Prop) (s : cell) :
  (forall c, on_board c -> on (fst s + fst c, snd s + snd c)) -> gets_five on 39 empty_board.
Proof. intros H. apply (carries_over on s H 39 empty_board); [intros c _; auto | exact first_player_wins_within]. Qed.

(* For example on every board with at least 11 rows and 11 columns ... *)
Theorem five_on_rectangles (rows columns : Z) :
  11 <= rows -> 11 <= columns -> gets_five (fun c => 0 <= fst c < rows /\ 0 <= snd c < columns) 39 empty_board.
Proof. intros H1 H2. apply five_on_larger_boards with (0, 0). unfold on_board, size. intros c H. cbn. lia. Qed.

(* ... and on the endless board. *)
Theorem five_on_the_endless_board : gets_five (fun _ => True) 39 empty_board.
Proof. now apply five_on_larger_boards with (0, 0). Qed.

Print Assumptions five_on_larger_boards.
