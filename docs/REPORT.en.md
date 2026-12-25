# Black wins freestyle Gomoku on the 11×11 board

Status: 24 December 2026. This is the short English version of the [Korean report](REPORT.md).
All programs, books, Coq files and Lean files are in [this repository](..).
There is also a longer [draft of a paper](paper-draft.pdf). It was written by an AI (Claude Code), and the author has not revised it yet.

**On the 11×11 board the player who moves first can force a win in freestyle Gomoku.** The winning first move we found is not the centre f6 but a cell next to it, f5. Black chooses the first move, so one winning first move is enough; whether the centre wins as well is a separate question and still open. Black needs at most 39 stones, so the game is over by move 77.

**The statement itself is not new.** Chinese Gomoku players have written since at least 2016 that Black wins on 11×11 with a first move one cell off the centre, and that the centre does not win. We found these remarks only after our search had finished. We found no proof that others can check. What we add is a complete proof that anyone can check again, down to two proof assistants.

The proof covers all 120 replies of White, 65 up to the mirror symmetry of the position after f5. It has been checked by four programs. Two of them are written and proven correct inside a proof assistant, one in Coq and one in Lean 4. It has not been reviewed by anyone in the field yet. If you know of an earlier proof or find a mistake, please [open an issue](https://github.com/baesunghu/gomoku-11x11-proof/issues).

![Black's first move f5, and the answer to each reply of White](images/11x11_f5.svg)

The black stone is the first move. The label of every other cell is Black's answer if White replies there.

## The theorems

They are proven in Coq, in [`formal/Main.v`](../formal/Main.v).

```coq
Theorem first_player_wins_within : wins_within 39 empty_board.

Theorem first_player_wins : black_wins empty_board.

Theorem first_player_has_a_winning_strategy : exists s, winning_strategy s empty_board.

Theorem second_player_cannot_hold : ~ holds White empty_board.
```

The first three are proven a second time, from new definitions, in Lean 4 ([`lean/Main.lean`](../lean/Main.lean)):

```lean
theorem first_player_wins_within : WinsWithin 39 empty
```

The first says that Black can force five in a row with at most 39 black stones. We did not try to make this number small. The second and the third say in two ways that Black can force a win, by moves and by an explicit strategy; [`Value.v`](../formal/Value.v) proves that the two definitions agree. The fourth says that White cannot even force a draw. By symmetry e6, g6 and f7 are winning first moves as well (`four_winning_first_moves` in the same file).

The rules are freestyle: five **or more** in a row win, there are no forbidden moves, and a full board is a draw. No opening restriction is used.

**Larger boards, if White only defends.** Suppose that five in a row of White do not count, so that White can only try to stop Black. For this game the theorem carries over to every board that contains an 11×11 square, finite or not: Black makes five in a row with at most 39 stones (`five_on_larger_boards` in [`Larger.v`](../formal/Larger.v) and [`Larger.lean`](../lean/Larger.lean)). Black plays inside the square and pretends, whenever White plays outside of it, that White has taken an empty cell of the square. In ordinary Gomoku this argument fails, because the stones outside can help White to a five or a four. So the theorem says nothing about ordinary Gomoku on 12×12 or 14×14. The argument is well known ([Czifra et al., 2021](https://arxiv.org/abs/2107.05363) use it to go from 15×15 to the endless board); here it starts from 11×11.

## What has to be trusted

- [`Game.v`](../formal/Game.v), about one page: the rules and the definition of "Black can force a win".
- Coq, including its primitive integers and arrays, which do the computing. The same files have been checked completely with two versions, Coq 8.18 and Rocq 9.3.1 (Rocq is the new name of Coq). All lists and the theorem have also been accepted with the second way in which Coq can compute; it runs the checker as machine code instead of bytecode ([`native.py`](../formal/native.py), with Coq 8.18, Coq 8.20.1 and Rocq 9.3.1). And rocqchk, the small separate checker that comes with Rocq, has gone over all compiled files and computed every list once more ([`recheck.py`](../formal/recheck.py)). The plain kernel of Coq, which needs no such machine and is about 50 times slower, gives the same answers on a small position out of each of the 65 lists and has accepted the whole list of 1.f5 a10, 120,372 moves ([`test_kernel.py`](../tests/test_kernel.py)). We compared the development with the [list of known critical bugs](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md) that comes with version 9.3.1 (109 entries) and found none that it touches ([details in Korean](../formal/COQ_BUGS.md)).

The Lean proof does not rest on Coq at all. The rules ([`Game.lean`](../lean/Gomoku/Game.lean)), the checker and the proof that it is right were written once more for Lean; only the lists of Black's moves are shared, and they need no trust. Its price is that Lean runs the checker as compiled code (`native_decide`), so one has to trust Lean's compiler as well as its kernel ([details in Korean](../lean/README.md)). If the rules are written down correctly, both proofs can be wrong together only if two separately built systems fail in the same place.

The search programs, the neural networks and the certificates do not have to be trusted. The checker is written in Coq and proven sound there, and Coq itself has run it on the lists of all 65 replies, 15,419,450 moves of Black in total. The Lean checker has read the same lists. For each move of Black it tries all replies of White, cell by cell. Two more checkers, in C++ and in Python, share no code with the prover or with each other. The C++ one has verified all 7,610,995 lines, the Python one 200 random lines of each certificate.

The three complete checks (Coq 8.18, Rocq 9.3.1 and Lean 4) have also been run on the computers of GitHub, from nothing but the files of this repository, and all of them succeeded ([log](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51606134215)). The same computers have made the 65 certificates once more from the books and checked them with the C++ and Python checkers ([log](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51632471230)). A Windows computer has done the same with programs made by the compiler of Microsoft ([log](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51621701303)). Computers of GitHub have also run `native.py` and `recheck.py` ([log](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51621224578)). All this runs again whenever one of the files concerned changes. GitHub deletes its logs after about 90 days; [copies are kept here](logs/README.md).

Two mistakes were found and repaired on the way, and both are worth knowing. The C++ checker once read "all replies except these" too generously (the 65 certificates of this result have no exceptions). And the first definition of "winning strategy" would have counted a strategy that fills the board, which is a draw; the definition by moves was right. No proof assistant can find a mistake of the second kind. That is why `Game.v` should be read by people; [`Examples.v`](../formal/Examples.v) shows on small examples what its definitions say.

We have tested the definitions in two more ways. With another size of the board and another length of the row they describe other games, and the answers are the known ones: Black cannot force a win in tic-tac-toe, but can with three in a row on a 4×4 board ([`SmallBoards.v`](../formal/SmallBoards.v), [`SmallBoards.lean`](../lean/SmallBoards.lean)). The definition of five in a row agrees with a few lines of Python on 460 boards. It also agrees with the 65 games against a strong engine (see below), which we have replayed inside Coq and Lean: every move is legal, and only the last one makes five in a row (`tests/test_rules.py`).

## How the proof was found

- **Threat search.** Proof-number search over moves that must be answered at once, with relevance zones: a reply outside the zone loses to the same attack.
- **Quiet moves.** A second proof-number search over all other moves of Black. A small network, trained only on positions that the prover had solved itself, predicts how expensive each branch will be.
- **Two levels for the hard positions.** The strong open-source engine [Rapfi](https://github.com/dhbloo/rapfi) names candidate moves and gives scores, and the prover decides. This is job-level proof-number search in the sense of Wu et al. (2010).
- **The right first move.** We began with the centre and got stuck after White's two contact replies. A best-first minimax search over engine scores, run on all first moves for half an hour, gave 269 points to f5, at most 80 to any other move and 18 to the centre (0 is an even game). The proof for f5 then took about 50 minutes on four processor cores.
- **What the learning is worth.** We let the prover alone, without the engine and without any known positions, search each of the 65 replies on one core for at most two minutes (`tools/compare.py`). With the learned tables (they order the threats) and the network it solves 60; the median time is 3.1 seconds. Without the network it solves 46, with 3.6 times the work on those that it solves (median). With untrained tables and the network it solves 60 with 5.5 times the work, and with neither it solves none. The 60 are the replies that do not touch the stone on f5. The five that touch it stay unsolved even after ten minutes; they were solved with the engine as adviser.

What is stored is small: 24,000 quiet moves in 65 files. Everything else is found again by the threat search when the certificate is rebuilt.

## How to check it

One case, a few minutes (Ubuntu 24.04, Coq 8.18):

```bash
sudo apt install coq python3
```

```bash
formal/verify.sh f5-a1
```

All 65 cases and the theorem, one to one and a half hours on four cores:

```bash
formal/verify.sh
```

The same in Lean 4 ([installation](https://lean-lang.org/install/)), about ten to thirty minutes on four cores:

```bash
cd lean && python3 lists.py && lake build
```

Without installing anything: fork the repository, enable the workflows on the Actions tab of the fork and start `proof` with "Run workflow". The computers of GitHub then check everything with Coq 8.18, Rocq 9.3.1 and Lean 4. The slowest of the three takes one to one and a half hours.

## The longest game

![The longest game in the certificates: Black wins with move 77](images/11x11_longest.svg)

Black follows the certificates and White always gives the reply that costs Black the most stones. After 1.f5 f4 Black completes five in a row with move 77 (red circles). No other defence lasts longer against this strategy.

## Against a strong engine

We let the engine Rapfi play White, with two seconds for each move, one game for each of the 65 first replies. Black played only what the certificates say (`tools/duel.py`). Black won all 65 games, after 21 to 47 moves ([the games](rapfi_games.txt)). This adds nothing to the proof, but it shows that the rules of the proof are those of a program that other people have written.

## The centre as first move

This is what we know about 1.f6 ([`Centre.v`](../formal/Centre.v); Coq accepted it in an earlier run, see section 3 of [`RESULT.txt`](../formal/RESULT.txt)):

- If White's first stone does not touch the centre stone (112 of 120 cells), Black wins.
- If it does, Black plays g5, and every reply but one, e7, loses.
- That leaves two positions with four stones, f6 e5 g5 e7 and f6 f7 g5 e7 (Black to move). Both look like draws to the engine: along the best line for both sides the score sinks to 2 and 4 points, where 0 is an even game. In 28 games that the engine played against itself from there, Black won only one, although Black had ten times as much time (2 s against 0.2 s a move). From proven positions Black won all 28 under the same conditions. This is evidence, not proof. It agrees with what the Chinese players say about the centre.

## What was known

For 11×11, in Chinese and without proofs, as far as we can tell:

- [an article copied to several sites](https://m.hantongwen.com/info/tiyu/201682/PWCQRNAZPWUY.shtml) (August 2016): on 11×11 White cannot stop Black's first move, but the centre does not win, because White defends with a diagonal contact move;
- [a blog post](https://lccurious.github.io/blog/2018/Black-First-Won/) (2018): the (11, 11, 5) game is a first-player win;
- [a video](https://www.bilibili.com/video/BV1xJ41187Mh/) (January 2020) with the title "11×11 board, Black wins (no forbidden moves)";
- [an answer on Zhihu](https://www.zhihu.com/question/52004780) (undated): strong engines find the win easily, the first move has to be one cell off the centre, and there is no rigorous proof that 10×10 is a draw;
- [another question on Zhihu](https://www.zhihu.com/question/24053236) and [a copy of an answer to it](https://blog.csdn.net/weixin_30273501/article/details/99119189) (undated): 15×15 is a first-player win, and research has found that 11×11 is one as well. The research is not named.

We could read only the excerpts that a search engine shows, not the pages themselves. We have looked for the research that the last one speaks of and not found it. A [paper of 2021](https://arxiv.org/abs/2107.05363) that sums up the known results names 15×15 as the only win of the first player, and the Wikipedia article on [m,n,k-games](https://en.wikipedia.org/wiki/M,n,k-game) has not mentioned 11×11 in any of the versions since 2006 that we have opened.

For other boards:

- 5×5, 6×6 and 7×7 are draws ([C.-Y. Chen](https://ndltd.ncl.edu.tw/cgi-bin/gs32/gsweb.cgi/login?o=dnclcdr&s=id%3D%22101NTNU5392053%22.&searchmode=basic), master's thesis about these three sizes, National Taiwan Normal University, 2013; we know it from [Czifra et al.](https://arxiv.org/abs/2107.05363)). 8×8 is a draw as well, and 7×7 was solved once more (Hsu, Ko, Hsueh, Wu and others, [ICGA Journal 2018](https://content.iospress.com/articles/icga-journal/icg180061) and [TCS 2020](https://ir.lib.nycu.edu.tw/handle/11536/154088?locale=en)).
- 15×15 is a win for Black (Allis, 1994). P. Yan has proven in Lean 4 that Black can win within 33 moves of both players ([paper](https://doi.org/10.5281/zenodo.25231850), December 2026; [repository](https://github.com/imxiaoker/gomoku-15x15-proof)). Two more proofs in Lean 4 have been announced on GitHub: [within 33 moves](https://github.com/UnknownGlyph/gomoku15-exact-bounds) and [within 81 moves](https://github.com/ricolalemon/gomoku-15x15-lean).
- On the endless board Black wins as well, within 35 moves of both players ([G. Liu](https://doi.org/10.5281/zenodo.24143200), a computer-assisted proof of November 2026).
- 13×13 is called a first-player win by the [ICGA](https://icga.org/icga/games/go-moku/). We have not seen the proof.
- For 9×9, 10×10, 12×12 and 14×14 we found no published proof. We may have missed one.

So every square board from 5×5 to 8×8 has a proof of its own that it is a draw. Together with them the theorem says that the smallest square board on which Black wins is 9×9, 10×10 or 11×11. (An earlier version of this report derived the smaller boards from 8×8. For ordinary Gomoku we know of no theorem that allows this. It is allowed in the game in which White only blocks.)

How fast can Black win on 11×11? Yan's paper also proves that on every board White can prevent five in a row among Black's first nine stones. If N is the smallest number of moves of both players within which Black can force the win, then 19 ≤ N ≤ 77. The upper bound is our theorem.

## How to cite

Bae, S. (2026). *Black wins 11×11 freestyle Gomoku: a machine-checked proof in Coq and Lean*. Zenodo. [doi:10.5281/zenodo.25616510](https://doi.org/10.5281/zenodo.25616510) (all versions; version 1.0.0 is [10.5281/zenodo.25616511](https://doi.org/10.5281/zenodo.25616511)).

## Who did what

The question, the decision to concentrate on 11×11 and the demand for a rigorous check come from the owner of this repository, as part of an earlier [Gomoku AI project](https://github.com/baesunghu/omok-ai). The programs, the Coq and Lean proofs and this text were written by an AI, Claude Code, in December 2026.
