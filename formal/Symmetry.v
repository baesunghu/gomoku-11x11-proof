(* Turning or mirroring the board does not change who wins. If Black's first stone stays where it is, it is enough to look
   at one of several equivalent white replies: up to eight for the centre, up to two for the other cells of the middle column. *)
From Coq Require Import ZArith List Bool Lia.
Require Import Game.
Import ListNotations.
Open Scope Z_scope.

Definition mirror (c : cell) : cell := (fst c, 10 - snd c).
Definition swap (c : cell) : cell := (snd c, fst c).

Section Turn.
  (* a map of the board that is its own inverse and maps rows of five to rows of five *)
  Variable t : cell -> cell.
  Hypothesis inv : forall c, t (t c) = c.
  Hypothesis board : forall c, on_board c -> on_board (t c).
  Hypothesis rows : forall c d, In d directions -> (forall k, 0 <= k < 5 -> on_board (along c d k)) ->
    exists c' d', In d' directions /\ forall k, 0 <= k < 5 -> exists j, 0 <= j < 5 /\ along c' d' k = t (along c d j).

  Definition turned (b : Game.board) : Game.board := fun c => b (t c).
  Lemma turned_legal b c : legal b c -> legal (turned b) (t c).
  Proof. intros [H E]. split; [auto | unfold turned; now rewrite inv]. Qed.
  Lemma turned_legal_back b c : legal (turned b) c -> legal b (t c).
  Proof. intros [H E]. split; [auto | exact E]. Qed.
  Lemma turned_place b c x d : place (turned b) (t c) x d = turned (place b c x) d.
  Proof.
    unfold turned, place. destruct (same c (t d)) eqn:E.
    - apply same_spec in E. subst c. rewrite inv. now rewrite same_refl.
    - apply same_false in E. replace (same (t c) d) with false; auto. symmetry. apply same_false. intros <-. apply E. now rewrite inv.
  Qed.
  Lemma turned_five b x : five b x -> five (turned b) x.
  Proof.
    intros (c & d & D & H). destruct (rows c d D (fun k K => proj1 (H k K))) as (c' & d' & D' & R).
    exists c', d'. split; auto. intros k K. destruct (R k K) as (j & J & ->). destruct (H j J) as [H1 H2].
    split; auto. unfold turned. now rewrite inv.
  Qed.
  Lemma turned_five_back b x : five (turned b) x -> five b x.
  Proof. intros H. apply turned_five in H. apply (five_ext (turned (turned b))); auto. intros c. unfold turned. now rewrite inv. Qed.

  Theorem turned_within n : forall b, wins_within n b -> wins_within n (turned b).
  Proof.
    induction n as [| n IH]; intros b W; [destruct W |]. destruct W as (c & L & W). exists (t c). split; [now apply turned_legal |].
    assert (E : forall d, place (turned b) (t c) Black d = turned (place b c Black) d) by (intros; apply turned_place).
    destruct W as [F | [[r0 R0] W]].
    - left. apply (five_ext (turned (place b c Black))); [intros d; now rewrite E | now apply turned_five].
    - right. split; [exists (t r0); apply (legal_ext (turned (place b c Black))); [intros; now rewrite E | now apply turned_legal] |].
      intros r R.
      assert (L2 : legal (place b c Black) (t r)) by (apply turned_legal_back; exact (legal_ext _ _ _ E R)).
      assert (E2 : forall d, place (place (turned b) (t c) Black) r White d = turned (place (place b c Black) (t r) White) d).
      { intros d. rewrite (place_ext _ _ r White E). rewrite <- (inv r) at 1. apply turned_place. }
      destruct (W _ L2) as [N K]. split.
      + intros F. apply N. apply turned_five_back. now apply (five_ext _ _ White E2).
      + apply (within_ext n (turned (place (place b c Black) (t r) White))); [intros d; now rewrite E2 | now apply IH].
  Qed.
End Turn.

Lemma five_cases k : 0 <= k < 5 -> 0 <= 4 - k < 5. Proof. lia. Qed.
Lemma mirror_within n b : wins_within n b -> wins_within n (turned mirror b).
Proof.
  apply turned_within.
  - intros [r q]. unfold mirror. cbn [fst snd]. f_equal. lia.
  - intros [r q]. unfold on_board, mirror, size. cbn [fst snd]. lia.
  - intros [r q] d D H. unfold directions in D. cbn in D. destruct D as [<- | [<- | [<- | [<- | []]]]].
    + exists (r, 10 - (q + 4)), (0, 1). split; [cbn; auto |]. intros k K. exists (4 - k). split; [lia |].
      unfold along, mirror. cbn [fst snd]. f_equal; lia.
    + exists (r, 10 - q), (1, 0). split; [cbn; auto |]. intros k K. exists k. split; [lia |].
      unfold along, mirror. cbn [fst snd]. f_equal; lia.
    + exists (r, 10 - q), (1, -1). split; [cbn; auto |]. intros k K. exists k. split; [lia |].
      unfold along, mirror. cbn [fst snd]. f_equal; lia.
    + exists (r, 10 - q), (1, 1). split; [cbn; auto |]. intros k K. exists k. split; [lia |].
      unfold along, mirror. cbn [fst snd]. f_equal; lia.
Qed.
Lemma swap_within n b : wins_within n b -> wins_within n (turned swap b).
Proof.
  apply turned_within.
  - intros [r q]. reflexivity.
  - intros [r q]. unfold on_board, swap, size. cbn [fst snd]. lia.
  - intros [r q] d D H. unfold directions in D. cbn in D. destruct D as [<- | [<- | [<- | [<- | []]]]].
    + exists (q, r), (1, 0). split; [cbn; auto |]. intros k K. exists k. split; [lia |]. unfold along, swap. cbn [fst snd]. f_equal; lia.
    + exists (q, r), (0, 1). split; [cbn; auto |]. intros k K. exists k. split; [lia |]. unfold along, swap. cbn [fst snd]. f_equal; lia.
    + exists (q, r), (1, 1). split; [cbn; auto |]. intros k K. exists k. split; [lia |]. unfold along, swap. cbn [fst snd]. f_equal; lia.
    + exists (q + 4 * -1, r + 4), (1, -1). split; [cbn; auto |]. intros k K. exists (4 - k). split; [lia |].
      unfold along, swap. cbn [fst snd]. f_equal; lia.
Qed.

(* ---------- the position after Black's first move and White's reply ---------- *)
(* A first stone in the middle column stays where it is when the board is mirrored. *)
Lemma after_mirror n x r : wins_within n (after [(x, 5); r]) -> wins_within n (after [(x, 5); mirror r]).
Proof.
  intros H. apply mirror_within in H. revert H. apply within_ext. intros [a b]. unfold turned, after, go_on, place, mirror, same, empty_board.
  destruct r as [y z]. cbn [fst snd].
  destruct (y =? a) eqn:E1, (z =? 10 - b) eqn:E2, (10 - z =? b) eqn:E3, (x =? a) eqn:E4, (5 =? 10 - b) eqn:E5, (5 =? b) eqn:E6; cbn; auto; lia.
Qed.
(* The centre also stays where it is when rows and columns are swapped. *)
Lemma after_swap n r : wins_within n (after [(5, 5); r]) -> wins_within n (after [(5, 5); swap r]).
Proof.
  intros H. apply swap_within in H. revert H. apply within_ext. intros [a b]. unfold turned, after, go_on, place, swap, same, empty_board.
  destruct r as [y z]. cbn [fst snd].
  destruct (y =? b), (z =? a), (5 =? b), (5 =? a); cbn; auto.
Qed.

(* f is a winning first move: whatever White replies, Black then needs at most n more stones. *)
Definition wins_with (n : nat) (f : cell) : Prop := forall r, legal (after [f]) r -> wins_within n (after [f; r]).
(* Then the image of f wins, too. *)
Lemma wins_with_image n f (t : cell -> cell) : (forall c, t (t c) = c) -> (forall c, on_board c -> on_board (t c)) ->
  (forall b, wins_within n b -> wins_within n (turned t b)) -> wins_with n f -> wins_with n (t f).
Proof.
  intros inv board win W r [B E].
  assert (S : forall c d, same (t c) d = same c (t d)).
  { intros c d. destruct (same c (t d)) eqn:D; [apply same_spec in D; subst c; rewrite inv; apply same_refl |].
    apply same_false in D. apply same_false. intros <-. apply D. now rewrite inv. }
  assert (L : legal (after [f]) (t r)).
  { split; [auto |]. unfold after, go_on, place in E |- *. now rewrite <- S. }
  specialize (win _ (W (t r) L)). revert win. apply within_ext. intros c.
  unfold turned, after, go_on, place. now rewrite !S, inv.
Qed.
Lemma wins_with_mirror n f : wins_with n f -> wins_with n (mirror f).
Proof.
  apply wins_with_image; [| | exact (mirror_within n)].
  - intros [r q]. unfold mirror. cbn [fst snd]. f_equal. lia.
  - intros [r q]. unfold on_board, mirror, size. cbn [fst snd]. lia.
Qed.
Lemma wins_with_swap n f : wins_with n f -> wins_with n (swap f).
Proof.
  apply wins_with_image; [| | exact (swap_within n)].
  - intros [r q]. reflexivity.
  - intros [r q]. unfold on_board, swap, size. cbn [fst snd]. lia.
Qed.

(* all cells that can be reached from r by mirroring and swapping *)
Definition images (r : cell) : list cell :=
  let m := mirror in let s := swap in
  [r; m r; s r; m (s r); s (m r); s (m (s r)); m (s (m r)); m (s (m (s r)))].
Lemma images_win r : black_wins (after [(5, 5); r]) -> forall q, In q (images r) -> black_wins (after [(5, 5); q]).
Proof.
  intros H q Q. destruct (wins_within_some _ H) as [n K]. apply (within_wins n). unfold images in Q. cbn [In] in Q.
  destruct Q as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]];
    repeat first [apply after_mirror | apply after_swap]; exact K.
Qed.

(* the same for another first move in the middle column: a cell and its mirror image *)
Definition both (r : cell) : list cell := [r; mirror r].
Lemma both_within n x r : wins_within n (after [(x, 5); r]) -> forall q, In q (both r) -> wins_within n (after [(x, 5); q]).
Proof. intros H q [<- | [<- | []]]; [exact H | now apply after_mirror]. Qed.

(* ---------- from one list of replies to all of them ---------- *)
(* A check of all 121 cells: each is f, or left out, or an image of a cell in l. Won is black_wins or wins_within n. *)
Lemma covered_by (Won : board -> Prop) (f : cell) (image : cell -> list cell) (l : list cell) (skip : cell -> bool) :
  (forall w, Won (after [f; w]) -> forall q, In q (image w) -> Won (after [f; q])) ->
  forallb (fun r => same f r || skip r || existsb (fun w => existsb (same r) (image w)) l) all_cells = true ->
  (forall w, In w l -> Won (after [f; w])) ->
  forall r, legal (after [f]) r -> skip r = false -> Won (after [f; r]).
Proof.
  intros M A W r [B E] K. rewrite forallb_forall in A. specialize (A r (all_cells_spec r B)). rewrite K, orb_false_r in A.
  apply orb_true_iff in A. destruct A as [A | A].
  - exfalso. apply same_spec in A. subst r. unfold after, go_on, place in E. rewrite same_refl in E. discriminate.
  - apply existsb_exists in A. destruct A as (w & I & A). apply existsb_exists in A. destruct A as (q & Q & S).
    apply same_spec in S. subst q. exact (M w (W w I) r Q).
Qed.

(* Black's first move f wins within n + 1 stones if he wins within n after every reply to it. *)
Lemma first_move n f : legal empty_board f -> (forall r, legal (after [f]) r -> wins_within n (after [f; r])) -> wins_within (S n) empty_board.
Proof.
  intros L W. exists f. split; [exact L | right]. split.
  - destruct (cell_eq_dec f (0, 0)) as [-> | N]; [exists (0, 1) | exists (0, 0)]; (split; [unfold on_board, size; cbn; lia |]); unfold place, empty_board.
    + reflexivity.
    + now rewrite (proj2 (same_false _ _) N).
  - (* White has a single stone: five cells of a row cannot all be this one *)
    intros r R. split; [| exact (W r R)].
    intros (c & d & D & H). assert (H0 := proj2 (H 0 ltac:(lia))). assert (H1 := proj2 (H 1 ltac:(lia))). unfold place, empty_board in H0, H1.
    destruct (same r (along c d 0)) eqn:R0; [| destruct (same f (along c d 0)); discriminate].
    destruct (same r (along c d 1)) eqn:R1; [| destruct (same f (along c d 1)); discriminate].
    apply same_spec in R0, R1. pose proof (eq_trans (eq_sym R0) R1) as Q. unfold along in Q. injection Q as Q1 Q2.
    unfold directions in D. cbn in D. destruct D as [<- | [<- | [<- | [<- | []]]]]; cbn in Q1, Q2; lia.
Qed.
