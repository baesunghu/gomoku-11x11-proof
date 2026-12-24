(* A test of the definitions with games whose result is known. Game.v fixes the size of the board (11) and the length of a
   row (5). Here the same definitions are written with both numbers left open. The theorem "same" shows that 11 and 5 give
   back the definition that the main theorem uses; 3 and 3 give tic-tac-toe, where Black cannot force a win, as everybody
   knows; and with three in a row on a 4 x 4 board he can. Nothing depends on this file. *)
From Coq Require Import ZArith List Bool Lia.
Require Import Game.
Import ListNotations.
Open Scope Z_scope.

(* existsb and forallb of the library always go through the whole list; these two stop as soon as the answer is known *)
Fixpoint any (f : cell -> bool) (l : list cell) : bool := match l with [] => false | c :: l => if f c then true else any f l end.
Fixpoint all (f : cell -> bool) (l : list cell) : bool := match l with [] => true | c :: l => if f c then all f l else false end.
Lemma any_spec f l : any f l = true <-> exists c, In c l /\ f c = true.
Proof. replace (any f l) with (existsb f l); [apply existsb_exists |]. induction l as [| c l IH]; [reflexivity |]. cbn. now rewrite IH. Qed.
Lemma all_spec f l : all f l = true <-> forall c, In c l -> f c = true.
Proof. replace (all f l) with (forallb f l); [apply forallb_forall |]. induction l as [| c l IH]; [reflexivity |]. cbn. now rewrite IH. Qed.

Section Board.
Variables n k : Z.

(* ---------- the definitions of Game.v, for n x n boards and k in a row ---------- *)
Definition on_square (c : cell) : Prop := 0 <= fst c < n /\ 0 <= snd c < n.
Definition row (b : board) (x : color) : Prop :=
  exists c d, In d directions /\ forall i, 0 <= i < k -> on_square (along c d i) /\ b (along c d i) = Some x.
Definition free (b : board) (c : cell) : Prop := on_square c /\ b c = None.
Inductive wins (b : board) : Prop :=
| win_now : forall c, free b c -> row (place b c Black) Black -> wins b
| win_later : forall c, free b c ->
    (exists r, free (place b c Black) r) ->
    (forall r, free (place b c Black) r -> ~ row (place (place b c Black) r White) White) ->
    (forall r, free (place b c Black) r -> wins (place (place b c Black) r White)) ->
    wins b.

(* ---------- a program that tries everything ---------- *)
Definition count (m : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat m)).
Definition cells : list cell := list_prod (count n) (count n).
Lemma count_spec m i : In i (count m) <-> 0 <= i < m.
Proof.
  unfold count. rewrite in_map_iff. split; [intros (j & <- & H); apply in_seq in H; lia |].
  intros H. exists (Z.to_nat i). split; [lia | apply in_seq; lia].
Qed.
Lemma cells_spec c : In c cells <-> on_square c.
Proof. destruct c as [r q]. unfold cells, on_square; cbn [fst snd]. rewrite <- !count_spec. exact (in_prod_iff _ _ r q). Qed.

Definition on_squareb (c : cell) : bool := (0 <=? fst c) && (fst c <? n) && ((0 <=? snd c) && (snd c <? n)).
Lemma on_squareb_spec c : on_squareb c = true <-> on_square c.
Proof. unfold on_squareb, on_square. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. tauto. Qed.
Definition has (b : board) (c : cell) (x : color) : bool :=
  match b c, x with Some Black, Black => true | Some White, White => true | _, _ => false end.
Lemma has_spec b c x : has b c x = true <-> b c = Some x.
Proof. unfold has. destruct (b c) as [[|]|], x; split; congruence. Qed.
Definition freeb (b : board) (c : cell) : bool := on_squareb c && match b c with None => true | Some _ => false end.
Lemma freeb_spec b c : freeb b c = true <-> free b c.
Proof. unfold freeb, free. rewrite andb_true_iff, on_squareb_spec. destruct (b c); intuition congruence. Qed.
Lemma freeb_false b c : freeb b c = false <-> ~ free b c.
Proof. rewrite <- freeb_spec. destruct (freeb b c); split; congruence. Qed.
Definition rowb (b : board) (x : color) : bool :=
  any (fun c => if has b c x
                then any (fun d => forallb (fun i => on_squareb (along c d i) && has b (along c d i) x) (count k)) directions
                else false) cells.
Lemma along_zero c d : along c d 0 = c.
Proof. destruct c. unfold along. cbn [fst snd]. now rewrite !Z.mul_0_l, !Z.add_0_r. Qed.
Lemma rowb_spec b x : 0 < k -> rowb b x = true <-> row b x.
Proof.
  intros K. unfold rowb, row. rewrite any_spec. split.
  - intros (c & _ & H). destruct (has b c x); [| discriminate]. apply any_spec in H. destruct H as (d & D & H). rewrite forallb_forall in H.
    exists c, d. split; [exact D |]. intros i I. specialize (H i (proj2 (count_spec _ _) I)).
    apply andb_true_iff in H. now rewrite on_squareb_spec, has_spec in H.
  - intros (c & d & D & H). destruct (H 0) as [H0 S0]; [lia |]. rewrite along_zero in H0, S0. exists c. split; [now apply cells_spec |].
    rewrite (proj2 (has_spec _ _ _) S0). apply any_spec. exists d. split; [exact D |]. apply forallb_forall. intros i I.
    apply count_spec in I. apply andb_true_iff. rewrite on_squareb_spec, has_spec. now apply H.
Qed.

(* Can Black, to move, force a win with at most f more stones? *)
Fixpoint tries (f : nat) (b : board) : bool :=
  match f with
  | O => false
  | S f => any (fun c =>
      if freeb b c then
        let b := place b c Black in
        if rowb b Black then true else
        if any (freeb b) cells then
          all (fun r => if freeb b r then let b := place b r White in if rowb b White then false else tries f b else true) cells
        else false
      else false) cells
  end.
(* Black to move: can White always prevent a win of Black, when the board is full after at most f more black stones? *)
Fixpoint stops (f : nat) (b : board) : bool :=
  match f with
  | O => false
  | S f => all (fun c =>
      if freeb b c then
        let b := place b c Black in
        if rowb b Black then false else
        if any (freeb b) cells then
          any (fun r => if freeb b r then let b := place b r White in if rowb b White then true else stops f b else false) cells
        else true
      else true) cells
  end.

Lemma tries_sound f : 0 < k -> forall b, tries f b = true -> wins b.
Proof.
  intros K. induction f as [| f IH]; intros b H; [discriminate |]. cbn [tries] in H. apply any_spec in H. destruct H as (c & _ & H).
  destruct (freeb b c) eqn:L; [apply freeb_spec in L | discriminate]. cbv zeta in H.
  destruct (rowb (place b c Black) Black) eqn:F; [now apply win_now with c; [| apply rowb_spec] |].
  destruct (any (freeb (place b c Black)) cells) eqn:E; [| discriminate].
  apply any_spec in E. destruct E as (r0 & _ & R0). apply freeb_spec in R0. rewrite all_spec in H.
  assert (A : forall r, free (place b c Black) r -> rowb (place (place b c Black) r White) White = false /\ tries f (place (place b c Black) r White) = true).
  { intros r R. specialize (H r (proj2 (cells_spec r) (proj1 R))). rewrite (proj2 (freeb_spec _ _) R) in H.
    destruct (rowb (place (place b c Black) r White) White); [discriminate | auto]. }
  apply win_later with c; [exact L | now exists r0 | |]; intros r R; destruct (A r R) as [A1 A2].
  - intros W. apply rowb_spec in W; [congruence | exact K].
  - now apply IH.
Qed.
Lemma stops_sound f : 0 < k -> forall b, stops f b = true -> ~ wins b.
Proof.
  intros K. induction f as [| f IH]; intros b H W; [discriminate |]. cbn [stops] in H. rewrite all_spec in H.
  destruct W as [c L F | c L [r0 R0] N W]; specialize (H c (proj2 (cells_spec c) (proj1 L)));
    rewrite (proj2 (freeb_spec _ _) L) in H; cbv zeta in H.
  - rewrite (proj2 (rowb_spec _ _ K) F) in H. discriminate.
  - destruct (rowb (place b c Black) Black); [discriminate |].
    assert (E : any (freeb (place b c Black)) cells = true) by (apply any_spec; exists r0; split; [apply cells_spec, R0 | now apply freeb_spec]).
    rewrite E in H. apply any_spec in H. destruct H as (r & _ & H). destruct (freeb (place b c Black) r) eqn:R; [apply freeb_spec in R | discriminate].
    destruct (rowb (place (place b c Black) r White) White) eqn:Q; [apply (N r R), rowb_spec; [exact K | exact Q] | exact (IH _ H (W r R))].
Qed.
End Board.

(* With 11 and 5 this is the definition that the main theorem uses. *)
Theorem same b : black_wins b <-> wins 11 5 b.
Proof.
  split.
  - induction 1 as [b c L F | b c L R N W IH]; [now apply win_now with c | now apply win_later with c].
  - induction 1 as [b c L F | b c L R N W IH]; [now apply wins_now with c | now apply wins_later with c].
Qed.

(* Tic-tac-toe: Black cannot force a win. *)
Theorem tic_tac_toe : ~ wins 3 3 empty_board.
Proof. apply (stops_sound 3 3 5); [lia | now vm_compute]. Qed.

(* Three in a row on a 4 x 4 board: Black can. *)
Theorem three_on_four : wins 4 3 empty_board.
Proof. apply (tries_sound 4 3 3); [lia | now vm_compute]. Qed.

Print Assumptions same.
Print Assumptions tic_tac_toe.
Print Assumptions three_on_four.
