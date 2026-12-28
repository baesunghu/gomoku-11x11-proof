# 남은 문제와 이어서 하는 법

2026-12-25 기준. 작업이 중간에 끊겨도 이 파일만 읽으면 이어서 할 수 있게 적었다. 새 Claude 세션에서는 "`NEXT.md`를 읽고 이어서 해 줘"라고 하면 된다.

질문은 하나였다. **11×11 자유룰 오목에서 흑은 반드시 이기는가?** 답은 "그렇다"이고, 첫 수는 f5다.

## 1. 지금 상태

| 무엇 | 상태 |
|---|---|
| 첫 수 f5, 백의 응수 전부(좌우 대칭을 하나로 세면 65가지) | 흑 필승. 증명이 `books/11x11/f5/f5-*.book`에 있다 |
| C++ 채점기 `src/check.cpp` | 증명서 65개의 모든 줄이 통과 |
| Python 채점기 `tools/check.py` | 증명서마다 무작위로 뽑은 200줄이 통과 |
| Coq `formal/Main.v` | `first_player_wins_within : wins_within 39 empty_board`. Coq 8.18과 Rocq 9.3.1에서 전부 확인했다. 기록은 `formal/RESULT.txt` |
| Lean `lean/Main.lean` | `first_player_wins_within : WinsWithin 39 empty`. Lean 4.35에서 전부 확인했다. 기록은 `lean/RESULT.txt` |
| 첫 수 f6(정중앙) | 백의 응수 20가지 가운데 18가지는 흑 필승. 나머지는 국면 두 개(f6 e5 g5 e7, f6 f7 g5 e7)가 **아직 모름**. `formal/Centre.v`. 12월 28일에 두 시간씩 더 탐색했지만 못 풀었다([기록](docs/CENTRE.md#12월-28일에-두-시간-더-파-보았다)) |

## 2. 먼저 할 일

1. **새로운 것이 무엇인지 확실히 하기.** 11×11에서 흑이 이긴다는 말은 중국 오목 애호가들 사이에 적어도 2016년부터 있었다(보고서 7절). 확인할 수 있는 증명이나 전체 수순(地毯谱)까지 이미 공개되어 있는지는 모른다. 작업 환경에서 막혀 있어 못 연 페이지를 직접 열어 본다: [知乎 답변](https://www.zhihu.com/question/52004780), 11×11도 흑 필승이라는 "연구 결과가 있다"고 적은 [知乎의 다른 질문](https://www.zhihu.com/question/24053236), [영상](https://www.bilibili.com/video/BV1xJ41187Mh/), [옮겨 실린 글](https://m.hantongwen.com/info/tiyu/201682/PWCQRNAZPWUY.shtml), [ICGA 위키](https://wiki.icga.org/index.php/Gomoku_Family).
2. **연구자의 검토 받기.** 아직 이 분야의 연구자가 보지 않았다. 무엇을 물어볼지는 [보고서](docs/REPORT.md) 9절에 있다.
3. **고친 판을 Zenodo에 올리기.** 이 저장소에서 GitHub 릴리스를 만들면 Zenodo가 자동으로 새 버전을 올리고 DOI를 붙인다. 먼저 `CITATION.cff`의 버전과 날짜를 바꾼다.
4. **다른 사람이 다시 확인하기.** `formal/verify.sh`나 `lean/`의 `lake build`를 돌려 `RESULT.txt`와 비교한다. Coq 두 버전과 Lean으로, 작업한 컴퓨터와 [GitHub의 컴퓨터](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51606134215)에서 확인했다. 하지만 모두 우리가 적어 둔 명령을 돌린 것이다. 다른 사람이 직접 확인한 것은 무게가 다르다.
5. **정의 읽어 보기.** `formal/Game.v`의 앞부분 한 쪽이 오목 규칙과 맞는지 사람이 읽어야 한다. 이 증명에서 사람이 판단해야 하는 유일한 부분이다. 한국어 해설은 `formal/GAME.md`에 있다. 실제로 "필승 전략"의 정의에서 구멍을 하나 찾아 고친 적이 있다(보고서 3절). `formal/Examples.v`의 예제를 같이 보면 쉽다.
6. **논문으로 쓴다면.** 영어 초안이 [`docs/paper-draft.pdf`](docs/paper-draft.pdf)에 있다. AI가 쓴 글이고 저자가 아직 확인하지 않았으므로 이대로 투고하지 않는다. 저자가 모든 문장을 확인하고 고쳐 쓴 판을 낸다(LaTeX 원본은 저자가 따로 보관한다). 낼 곳으로는 추천인이 없어도 되는 [Zenodo](https://about.zenodo.org/policies/)와, 처음 낼 때 [추천](https://info.arxiv.org/help/endorsement.html)이 필요한 arXiv가 있다. 두 곳 모두 AI는 저자가 될 수 없고, 내용은 저자가 전부 책임진다([Zenodo 규정](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors), [arXiv 규정](https://info.arxiv.org/help/moderation/index.html)). 방법이 얼마나 도움이 되었는지 보여 주는 비교 실험은 끝났다(보고서 2절, `docs/data/`). 꼭 인용할 것은 Allis(1994), 7×7·8×8 논문, 2026년에 나온 15×15와 끝없는 판의 증명들, 중국 커뮤니티의 글이다(보고서 7절).

## 3. 더 알아볼 만한 것

- **가장 작은 판 찾기.** 흑이 이기는 가장 작은 정사각형 판은 9×9, 10×10, 11×11 가운데 하나다(5×5부터 8×8까지는 크기마다 무승부라는 증명이 있다). 9×9와 10×10이 무승부라는 것을 증명하면 "11×11이 가장 작은 판"이라는 깔끔한 정리가 된다. 가장 값진 다음 목표로 보인다. 대신 어렵다. 무승부 증명은 흑의 모든 수를 막아 내야 하고, 8×8도 2018년에야 풀렸다.
- **정중앙은 이기는 첫 수인가?** 엔진에게 깊이 물어보면 백이 버틸 것 같다. 그렇다면 "정중앙은 비기고 한 칸 옆은 이긴다"는 재미있는 결과가 된다. 하지만 비긴다는 증명은 이긴다는 증명보다 훨씬 어렵다.
- **이기는 첫 수는 몇 개인가?** 대칭을 빼면 첫 수는 21가지다. 지금 아는 것은 f5(와 대칭인 e6, g6, f7)가 이긴다는 것뿐이다.
- **증명 줄이기.** 외워야 하는 조용한 수를 줄이면 사람이 이해할 수 있는 전략에 가까워진다. 응수마다 다른 셋째 수를 써 보고 가장 짧은 것을 고르는 일부터 하면 된다.
- **더 빨리 이기기.** 지금 증명은 흑이 돌을 많아야 39개 쓴다는 것까지 보장한다. 짧은 승리를 노린 적은 없어서 많이 줄일 수 있을 것이다. 15×15에서는 33수 안에 이긴다는 것이 Lean으로 증명되어 있고, 어떤 판에서든 19수는 필요하다는 증명도 있다([Yan, 2026](https://doi.org/10.5281/zenodo.25231850)). 그래서 11×11의 답은 19와 77 사이다.
- **더 큰 판.** 증명을 찾지 못한 것은 12와 14다. 13×13과 15×15는 흑 필승으로 알려져 있으니 다시 할 까닭이 없다. 한 크기에서 이긴다고 다른 크기에서도 이긴다는 보장은 없어서 판마다 따로 증명해야 한다. 백이 막기만 하는 게임이라면 보장이 있다(`formal/Larger.v`).
- **규칙 바꾸기.** 정확히 다섯 개일 때만 이기는 규칙(표준 오목)이나 렌주는 따로 풀어야 한다.

## 4. 이어서 돌리는 법

저장소의 맨 위 폴더에서 한다. 언제 꺼도 되고, 같은 명령을 다시 치면 이어서 한다. 아래는 Linux 기준이고, Windows에서는 `build\batch11.exe`처럼 적는다(Windows에서는 증명기와 채점기만 돌려 보았다. `batch11`은 빌드만 해 보았다).

먼저 엔진을 준비한다. `tools/rapfi_11x11.patch`의 앞부분에 적힌 대로 Rapfi를 받아 고치고 빌드해서 한 폴더에 모은다. 여기서는 그 폴더를 `rapfi`라고 적는다.

어디가 유망한지 물어보기(증명은 아니다):

```bash
python3 tools/compass.py state/pos1 --engine rapfi --jobs 4 --minutes 60 f6 e5 g5 e7
```

증명하기. `--compass`를 붙이면 나침반이 찾은 좋은 수부터 본다:

```bash
python3 tools/deep.py state/pos1 --batch build/batch11 --net net/threat.net --guide net/guide11.net --engine rapfi --engine-time 0.5 --compass state/pos1.json --known "books/11x11/open/*.book" --jobs 4 --hours 8 f6 e5 g5 e7
```

마지막 줄이 `SOLVED`면 증명기가 이기는 길을 찾은 것이다. 찾은 것은 `state/pos1.book`에 있다.

첫 수 하나가 통째로 풀리면 증명서 만들기와 채점을 한꺼번에 한다.

```bash
python3 tools/finish.py build/f5 --known "books/11x11/f5/*.book" --jobs 4 f5
```

국면 하나만 할 때는 이렇게 한다. `VERIFIED`가 나와야 끝난 것이다.

```bash
build/prove11 --net net/threat.net --guide net/guide11.net --known state/pos1.book --cert build/pos1.cert f6 e5 g5 e7
```

```bash
build/check build/pos1.cert
```

이길 수 없을 것 같은 응수를 빼고 나머지만 증명하려면 `--except e7`처럼 적는다.

## 5. 새 결과를 Coq로 확인하는 법

```bash
g++ -std=c++20 -O3 -march=native -o build/export formal/export.cpp -pthread
```

```bash
mkdir -p build/moves && build/export build/f5-a1.cert build/moves/f5-a1.moves && (cd formal && python3 moves.py pack ../build/moves && ./verify.sh f5-a1)
```

목록의 이름이 곧 국면이다. `f5-a1`은 1.f5 a1 다음이라는 뜻이다. 응수를 빼고 이긴 목록은 `formal/moves/left_out.txt`에 뺀 응수가 적힌다. `build/export`가 있으면 `finish.py`가 이 목록까지 만들어 준다. 첫 수 f5의 목록을 바꾸었다면 Lean으로도 확인한다(`cd lean && python3 lists.py && lake build`).

## 6. 해 보니 이런 것이 통했다

- **안 풀리면 첫 수를 의심한다.** 정중앙에서 몇 시간 동안 못 푼 문제가 첫 수를 한 칸 옮기자 한 시간 안에 풀렸다. 모든 첫 수를 나침반(`compass.py`)으로 재 본 것이 계기였다.
- 엔진이 볼 곳을 정하고 증명기가 판정하는 두 층짜리 탐색 (`tools/deep.py`)
- 엔진에게 시간을 충분히 주기. 한 번에 0.15초를 주면 헤매던 국면이 0.75초를 주자 1분 만에 풀렸다 (`--engine-time 0.5`).
- 백의 가장 좋은 응수 다섯 개만 먼저 보고, 그것이 다 풀린 다음에 나머지 응수를 한꺼번에 확인하기
- 짧은 시도에서는 "가망 없음"을 빨리 알아채고 그만두기 (`batch.cpp`의 `--enough`)

다시 해 볼 필요 없는 것. 재 보고 이득이 없어서 버렸다.

- 이긴 공격을 기억했다가 다른 응수에 먼저 써 보기
- 조용한 수로 만든 증명의 구역으로 응수 줄이기
- 위협 탐색의 한도를 두 단계로 나누거나 줄이기
- 가장 어려운 응수 하나에 집중하기
- 안내 신경망을 같은 크기로 더 학습하기 (세 번째 세대에서 거의 멈췄다)
