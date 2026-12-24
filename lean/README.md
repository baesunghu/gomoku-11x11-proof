# Lean으로 한 번 더 확인한 증명

[`formal/`](../formal/README.md)의 증명은 증명 검사 프로그램 **Coq** 하나에 기대고 있다. 여기서는 Coq와 따로 만들어진 다른 증명 검사 프로그램 **Lean 4**로 같은 정리를 확인한다. 따로 만들어진 두 프로그램이 똑같이 틀릴 가능성은 훨씬 작다.

Coq 파일을 번역기로 옮긴 것이 아니다. 오목 규칙의 정의, 채점기, "채점기가 통과시키면 정말로 흑이 이긴다"는 증명을 Lean으로 처음부터 다시 썼다. 같이 쓰는 것은 [흑이 둘 수의 목록](../formal/moves)뿐이고, 목록은 믿을 필요가 없다. 틀린 수가 있으면 채점기가 거절한다.

## 정리

[`Main.lean`](Main.lean)에 있다. 말의 뜻은 모두 [`Gomoku/Game.lean`](Gomoku/Game.lean)에 적혀 있다.

```lean
theorem first_player_wins_within : WinsWithin 39 empty

theorem first_player_wins : BlackWins empty

theorem first_player_has_a_winning_strategy : ∃ s, Winning s empty
```

차례대로 "빈 판에서 먼저 두는 흑은 자기 돌을 많아야 39개 쓰고 반드시 이길 수 있다", "숫자를 빼고, 흑이 반드시 이길 수 있다", "흑에게 필승 전략이 있다"는 뜻이다. 흑의 첫 수는 f5이고, 대칭인 e6, g6, f7도 이기는 첫 수다(`four_winning_first_moves`).

"반드시 이긴다"를 적는 세 가지 방법이 정확히 같은 뜻이라는 것도 증명했다([`Gomoku/Strategy.lean`](Gomoku/Strategy.lean)의 `blackWins_iff_within`, `blackWins_iff_strategy`).

## 다시 확인하는 법

[Lean을 설치](https://lean-lang.org/install/)하고 Python 3이 있으면 된다. 필요한 Lean 버전은 처음 실행할 때 알아서 받아진다.

```bash
cd lean && python3 lists.py
```

```bash
lake build
```

코어 4개로 약 10~30분 걸린다. 마지막에 정리가 의지하는 공리의 목록이 나온다. 목록이 길어서 [`Axioms.lean`](Axioms.lean)이 대신 세어 주고, 있으면 안 되는 공리가 하나라도 있으면 오류를 내고 멈춘다. 응수 하나만 확인하려면(백이 a1에 둔 경우) 이렇게 한다.

```bash
lake build Lists.F5_a1
```

틀린 목록은 정말 거절하는지 보려면(목록 하나를 여섯 가지로 망가뜨려 넣어 본다):

```bash
python3 refuse.py a1
```

## 무엇을 믿어야 하나

1. **`Gomoku/Game.lean`의 정의.** 오목의 규칙과 "반드시 이긴다"의 뜻이다. 사람이 읽고 맞는지 판단해야 하는 유일한 파일이다. [`Game.v` 해설](../formal/GAME.md)과 내용이 같다. 정의가 의도대로 작동하는지는 [`Examples.lean`](Examples.lean)의 작은 예제로 볼 수 있다.
2. **Lean.** 증명을 검사하는 핵심부와 **컴파일러**다.

컴파일러가 들어가는 까닭은 이렇다. 목록 65개를 채점하려면 계산이 아주 많이 필요하다. Coq에는 빠른 계산기가 핵심부 안에 있어서 그 안에서 끝낸다. Lean의 핵심부는 이만한 계산을 하기에는 느리다. 그래서 채점기를 기계어로 번역해 돌리고 그 답("통과")을 받아들인다(`native_decide`). 이 부분은 Coq 쪽보다 약하다. 대신 Coq와는 전혀 다른 길로 계산하므로, 두 결과가 같다는 것이 서로를 뒷받침한다.

Lean은 이것을 숨기지 않는다. 정리가 의지하는 공리를 물으면 이렇게 답한다.

- `propext`, `Classical.choice`, `Quot.sound`: Lean의 모든 수학이 쓰는 표준 공리 세 개
- `Gomoku.Lists.a1._native.native_decide.ax_1_1`처럼 생긴 것 65개: "기계어로 돌렸더니 채점기가 이 목록을 통과시켰다"(`accepts moves_a1 24 … = true`)는 사실이 응수마다 하나씩

다른 이름(특히 `sorryAx`)이 있으면 안 된다. 채점기가 옳다는 정리(`accepts_sound`)는 표준 공리 세 개만 쓴다.

## 파일

| 파일 | 내용 |
|---|---|
| `Gomoku/Game.lean` | 규칙과 "반드시 이긴다"의 뜻. **읽어야 하는 파일** |
| `Gomoku/Strategy.lean` | "반드시 이긴다"의 세 가지 정의가 같다는 증명 |
| `Gomoku/Symmetry.lean` | 판을 돌리거나 뒤집어도 승패가 같다는 증명 |
| `Gomoku/Cells.lean` | 칸의 모임을 64비트 정수 두 개로 나타내는 법과 그것이 맞다는 증명 |
| `Gomoku/Checker.lean` | 채점기 |
| `Gomoku/Board.lean` | 칸의 모임과 실제 판을 잇는 증명 |
| `Gomoku/Sound.lean` | **채점기가 옳다는 증명** (`accepts_sound`) |
| `Gomoku/Won.lean` | 목록 65개에서 "첫 수 f5가 이긴다"까지 가는 증명 |
| `Main.lean` | **빈 판에서 흑이 반드시 이긴다는 정리** |
| `Larger.lean` | 백이 막기만 하는 게임이라면 11×11보다 큰 모든 판에서도 흑이 이긴다는 정리 |
| `Axioms.lean` | 정리가 의지하는 공리를 세어 보고, 다른 것이 섞여 있으면 멈춘다 |
| `Examples.lean` | 정의가 무엇을 뜻하는지 보여 주는 작은 예제들 |
| `SmallBoards.lean` | 답을 아는 게임으로 정의를 시험해 본 것(틱택토, 4×4에서 세 개 잇기) |
| `lists.py` | 목록을 풀고 목록마다 작은 Lean 파일(`Lists/`)을 하나씩 만든다 |
| `refuse.py` | 거꾸로 시험하기. 맞는 목록을 여섯 가지로 망가뜨려 Lean이 모두 거절하는지 본다 |
| `RESULT.txt` | 지난 실행의 기록 |

채점기가 하는 일은 Coq 쪽과 같다([설명](../formal/README.md#채점기가-하는-일)). 두 채점기는 같은 목록에서 같은 개수의 수를 같은 순서로 꺼내 쓴다. 계산을 하는 방법은 다르다. Coq는 63비트 정수와 자기 계산기를 쓰고, Lean은 64비트 정수와 기계어를 쓴다.
