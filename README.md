# 11×11 오목은 먼저 두는 흑이 반드시 이긴다

[![proof](https://github.com/baesunghu/gomoku-11x11-proof/actions/workflows/proof.yml/badge.svg)](https://github.com/baesunghu/gomoku-11x11-proof/actions/workflows/proof.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25616510.svg)](https://doi.org/10.5281/zenodo.25616510)

[English](docs/REPORT.en.md) · [보고서](docs/REPORT.md) · [논문(AI가 쓴 초안, 영어)](docs/paper-draft.pdf) · [정의 읽는 법](formal/GAME.md) · [질문과 답](docs/QA.md) · [남은 문제](NEXT.md)

> **정리.** 11×11 자유룰 오목의 빈 판에서, 먼저 두는 흑에게는 백이 어떻게 두어도 이기는 전략이 있다. 흑은 자기 돌을 많아야 39개 쓰고, 늦어도 77번째 수에 이긴다.

자유룰은 다섯 개 **이상** 나란히 놓으면 이기고 금수가 없는 규칙이다. 판이 꽉 차면 무승부다. 이 정리는 서로 따로 만들어진 증명 검사 프로그램 두 개, Coq([`formal/Main.v`](formal/Main.v))와 Lean([`lean/Main.lean`](lean/Main.lean))으로 각각 확인했다.

```coq
Theorem first_player_wins_within : wins_within 39 empty_board.   (* Coq *)
```

```lean
theorem first_player_wins_within : WinsWithin 39 empty            -- Lean
```

![첫 수 f5와, 백이 각 칸에 두었을 때 흑의 다음 수](docs/images/11x11_f5.svg)

검은 돌이 흑의 첫 수 f5다. 다른 칸에는 백이 그 칸에 두었을 때 흑이 둘 자리가 적혀 있다. 그다음 수들은 모두 증명서에 있다.

- **이기는 첫 수는 정중앙이 아니라 바로 옆 칸이다.** 첫 수는 흑이 고르므로 이기는 첫 수가 하나 있으면 충분하다. 정중앙에 두어도 이기는지는 별개의 질문이고 아직 모른다([정중앙에서 시작하면](docs/CENTRE.md)).
- **백의 응수는 하나도 빼지 않았다.** 첫 응수 120가지와 그 뒤의 모든 응수를 끝까지 따졌다. 채점기 넷(C++, Python, Coq, Lean)이 모두 통과시켰다. 느린 Python만 무작위로 뽑은 일부를 보았고, 나머지 셋은 하나도 빼지 않고 보았다. Coq와 Lean의 채점기는 채점 방법이 옳다는 것까지 증명되어 있다.
- **다른 컴퓨터에서도 확인했다.** GitHub의 컴퓨터가 이 저장소의 파일만 가지고 Coq 8.18, Rocq 9.3.1, Lean 4로 처음부터 끝까지 돌려 모두 통과했다([실행 기록](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51606134215)). 증명서를 수첩에서 다시 만들어 C++와 Python으로 채점하는 것도 통과했다([실행 기록](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51632471230)).
- **새로운 것은 증명이다.** 흑이 이긴다는 말 자체는 중국 오목 애호가들 사이에 적어도 2016년부터 있었다. 누구나 다시 확인할 수 있는 증명은 찾지 못했다([보고서 7절](docs/REPORT.md#7-이미-알려진-것과-새로운-것)).
- **이 분야의 연구자가 아직 검토하지 않았다.** 틀린 곳이나 먼저 나온 증명을 안다면 [이슈](https://github.com/baesunghu/gomoku-11x11-proof/issues)로 알려 주면 고맙겠다.

*In English:* on the 11×11 board the player who moves first can force a win in freestyle Gomoku. This repository contains the complete strategy and two separate machine-checked proofs, one in Coq and one in Lean 4. See the [report in English](docs/REPORT.en.md). There is also a [draft of a paper](docs/paper-draft.pdf); it was written by an AI (Claude Code), and the author has not revised it yet.

## 직접 확인하기

셋 가운데 하나만 해도 된다.

### Coq로

Ubuntu 24.04의 기본 버전(8.18)이면 된다. Windows라면 WSL의 Ubuntu에서 한다.

```bash
sudo apt install coq python3
```

백이 a1에 둔 경우 하나만 확인하기(몇 분):

```bash
formal/verify.sh f5-a1
```

65가지 전부와 정리까지 확인하기(코어 4개로 1시간에서 1시간 반):

```bash
formal/verify.sh
```

마지막에 정리가 의지하는 가정의 목록이 나온다. Coq의 기계어 정수와 배열(`PrimInt63`, `Uint63`, `PArray`)뿐이어야 하고, 다른 것이 있으면 `verify.sh`가 오류를 내고 멈춘다. 지난 실행의 기록은 [`RESULT.txt`](formal/RESULT.txt)에 있고, 무엇을 믿어야 하는지는 [formal/README.md](formal/README.md)에 적혀 있다.

### Lean으로

[Lean](https://lean-lang.org/install/)과 Python 3이 필요하다. 65가지 전부와 정리까지 코어 4개로 약 10~30분 걸린다.

```bash
cd lean && python3 lists.py && lake build
```

마지막에 정리가 의지하는 공리의 목록이 나온다. 표준 공리 세 개와 응수 65가지의 채점 결과뿐이어야 한다. 다른 것이 있으면 `Axioms.lean`이 오류를 내고 멈춘다. 뜻은 [lean/README.md](lean/README.md)에 적혀 있다.

### 아무것도 설치하지 않고

GitHub 계정만 있으면 된다. 이 저장소를 포크하고, 포크한 저장소의 Actions 탭에서 워크플로를 켠 다음 `proof`를 골라 `Run workflow`를 누른다. GitHub의 컴퓨터가 Coq 8.18, Rocq 9.3.1, Lean 4로 전부 확인한다. 가장 느린 것이 1시간에서 1시간 반 걸린다.

### 두어 보기

**증명된 흑과 직접 두어 보려면** 저장소를 내려받아 `web/page/index.html`을 두 번 눌러 연다.

## 증명서를 다시 만들어 채점하기

증명기(`src/prove.cpp`)는 흑의 필승 수순을 찾는다. 빠르지만 틀릴 수 있다고 보고 믿지 않는다. 채점기(`src/check.cpp`, `tools/check.py`)는 증명기와 코드를 전혀 나누지 않는다. 오목 규칙만 알고, 백의 **모든** 응수를 직접 두어 보며 증명서를 확인한다.

Windows(VS 2022 Build Tools):

```bat
build.bat
build\prove11 --guide net\guide11.net --known books\11x11\f5\f5-a1.book --cert a1.cert f5 a1
build\check a1.cert
```

Linux/WSL:

```bash
./build.sh
build/prove11 --guide net/guide11.net --known books/11x11/f5/f5-a1.book --cert a1.cert f5 a1
build/check a1.cert
```

마지막 줄에 `VERIFIED`와 `claim: 11x11 freestyle, f5 a1, black to move: black wins`가 나오면 "1.f5 a1에서 흑이 반드시 이긴다"가 확인된 것이다. 파이썬 채점기(`python tools/check.py a1.cert --sample 300`)로 한 번 더 볼 수 있다(Linux에서는 `python` 대신 `python3`이라고 친다).
응수 65가지를 모두 확인하려면 `python tools/finish.py build/f5 --known "books/11x11/f5/*.book" f5`를 돌린다(코어 4개로 20분에서 1시간). 이 명령들은 GitHub의 Windows 컴퓨터와 Linux 컴퓨터에서 그대로 돌려 보았고, 65가지 모두 통과했다([Windows 기록](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51621701303), [Linux 기록](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51632471230)).

좌표는 `열 글자 + 행 번호`다. `f6`은 11×11의 한가운데, `a1`은 왼쪽 위 구석이다.

## 새 국면을 직접 풀어 보기

```bash
build/prove11 --guide net/guide11.net --seconds 600 --threads 4 --book my.book --cert my.cert f6 e5
```

- 돌은 흑부터 둔 순서대로 적는다. 백의 필승을 찾으려면 `--white`를 붙인다.
- 시간이 다 되어 못 풀어도 `my.book`에 그때까지 증명한 조각이 남는다. 다음에 `--known my.book`으로 이어서 돌린다.

## 어떻게 동작하나

**1. 연속 위협 탐색** (`src/threat.hpp`). 흑이 "막지 않으면 바로 이기는 수"만 계속 두어 이기는 수순을 찾는다. 백은 그 위협과 관계있는 칸에만 응수하면 된다. 관계있는 칸의 모임을 *구역*이라 부르고, 구역 밖의 수는 같은 수순으로 진다는 것을 이용한다(`src/fours.hpp`에 증명이 적혀 있다).

**2. 조용한 수 탐색** (`src/quiet.hpp`). 위협이 아닌 준비 수까지 넣어 증명을 넓힌다. 흑은 한 수만 찾으면 되고 백은 모든 응수를 확인해야 하므로, "증명에 드는 비용"이 가장 적어 보이는 갈래부터 연다(증명수 탐색).

**3. 안내 신경망** (`src/guide.hpp`). 각 수를 증명하는 데 드는 일의 양을 예측하는 작은 신경망이다(합성곱 32채널 × 5블록, 약 10만 파라미터). 증명기가 스스로 푼 국면으로만 학습했다. **무엇부터 볼지만 정하므로, 신경망이 틀려도 증명이 틀리지는 않는다.** 느려질 뿐이다.

**4. 수첩과 증명서.** 수첩(`.book`)에는 조용한 수만 적혀 있어 작다. 증명서(`.cert`)에는 증명에 나오는 모든 국면과 흑의 수가 있고, 수첩에서 언제든 다시 만들 수 있다. 채점기가 보는 것은 증명서다.

**5. 채점.** 증명서의 한 줄은 "이 국면에서 흑은 여기에 둔다"이다. 채점기는 그 수를 둔 다음 백의 모든 응수를 하나씩 두어 보고, 흑이 (1) 연속 4로 이기거나 (2) 증명서의 다른 줄로 이어지거나 (3) 백이 그 수를 두지 않은 셈 치고 계속 두어도 이기는지 확인한다.

## 폴더

| 위치 | 내용 |
|---|---|
| `src/board.hpp`, `fours.hpp` | 판, 모양 찾기, 연속 4 탐색, 구역 이론 |
| `src/net.hpp`, `threat.hpp` | 위협 탐색과 그 순서를 정하는 학습된 표 |
| `src/guide.hpp`, `quiet.hpp` | 안내 신경망, 조용한 수 탐색 |
| `src/cert.hpp`, `certify.hpp` | 수첩과 증명서 |
| `src/prove.cpp`, `check.cpp` | 실행 프로그램: 증명기, 채점기 |
| `src/train.cpp`, `lessons.cpp`, `train_guide.cpp` | 학습: 위협 표, 신경망용 자료 만들기, 안내 신경망 |
| `tools/campaign.py` | 백의 응수마다 문제를 나누어 오래 돌리고, 이어서 돌리는 도구 |
| `src/batch.cpp`, `tools/deep.py` | 어려운 국면용: 강한 엔진(Rapfi)이 볼 곳을 알려 주고, 이겼는지는 증명기가 정한다. 첫 수 f5의 증명은 이것으로 찾았다. 국면에 `pass`를 넣으면 백이 이기는 길도 찾는다 |
| `tools/finish.py` | 첫 수 하나가 다 풀렸을 때, 응수마다 증명서를 만들고 채점하고 Coq용 목록까지 만든다 |
| `tools/compass.py` | 흑이 이길 것 같은지 엔진에게 깊이 물어보는 나침반. 증명은 아니다. 첫 수를 f5로 바꾸게 한 도구다 |
| `tools/match.py` | 한 국면에서 엔진끼리 두게 해 보는 도구. 역시 증명은 아니다 |
| `tools/duel.py` | 엔진이 백을 잡고 증명서대로 두는 흑과 두게 하는 도구. [65판의 기보](docs/rapfi_games.txt) |
| `tools/rapfi.py`, `rapfi_11x11.patch` | 위의 도구들이 엔진과 대화하는 부분, 엔진을 11×11에서 쓰게 하는 수정 |
| `tools/check.py` | 읽기 쉽게 쓴 두 번째 채점기 |
| `tools/check_book.py` | 수첩의 국면마다 증명서를 만들어 채점한다. 끝나지 않은 탐색이 남긴 수첩이 정말 흑 필승인지 볼 때 쓴다 |
| `formal/` | 세 번째 채점기: 채점기가 옳다는 것 자체를 Coq로 증명했다 |
| `lean/` | 네 번째 채점기: 규칙의 정의부터 증명까지 Lean으로 처음부터 다시 썼다 |
| `web/page/index.html` | 증명된 흑과 직접 두어 보는 페이지. 두 번 눌러 열면 된다. `web/`의 나머지는 이 페이지를 만드는 도구다 |
| `docs/` | [보고서](docs/REPORT.md), [영어판](docs/REPORT.en.md), [논문 초안](docs/paper-draft.pdf)(영어. AI가 썼고, 저자가 아직 확인하고 고쳐 쓰지 않았다), [질문과 답](docs/QA.md), [정중앙에서 시작하면](docs/CENTRE.md), [실행 기록의 원본](docs/logs/README.md) |
| `net/` | 학습된 표와 신경망 |
| `books/11x11/f5/f5-*.book` | **11×11 필승 증명의 수첩.** 첫 수 f5 다음 백의 응수마다 하나씩 65개다 |
| `books/11x11/f6-*.book` | 첫 수 f6에서 채점기를 통과한 증명의 수첩 |
| `books/11x11/partial/` | 응수 하나만 빼고 이긴 국면의 수첩. `e5-g5-e7`은 f6 e5 g5 다음 e7을 뺀 모든 응수라는 뜻이다 |
| `books/11x11/open/` | 아직 안 풀린 국면(첫 수 f6)을 이어서 풀 때 쓰는 자료. 지금까지 증명한 국면을 모두 모았다 |
| `tests/` | `test_core.cpp`(모양·구역을 단순한 코드와 비교), `test_check.py`(채점기가 틀린 증명서를 거부하는지), `test_kernel.py`(Coq의 빠른 계산 장치와 핵심부의 답이 같은지), `test_rules.py`(Coq와 Lean에 적힌 규칙이 단순한 프로그램이나 엔진의 기보와 맞는지) |

## 어디서 왔나

이 증명은 오목 AI 프로젝트 [omok-ai](https://github.com/baesunghu/omok-ai)에서 시작해 저장소를 따로 냈다. 그때까지의 커밋도 함께 옮겼고, 커밋마다 원래 커밋이 적혀 있다. 누가 무엇을 했는지는 [보고서 8절](docs/REPORT.md#8-누가-무엇을-했나)에 있다.

## 인용하기

[Zenodo](https://doi.org/10.5281/zenodo.25616510)에 DOI와 함께 보관되어 있다. GitHub 화면 오른쪽의 "Cite this repository"에서 여러 형식으로 복사할 수 있다.

> Bae, S. (2026). *Black wins 11×11 freestyle Gomoku: a machine-checked proof in Coq and Lean* (v1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25616511

모든 판을 가리키는 번호는 [10.5281/zenodo.25616510](https://doi.org/10.5281/zenodo.25616510)이고, 위의 번호는 v1.0.0만 가리킨다.

## 라이선스

MIT다. 다만 `tools/rapfi_11x11.patch`는 GPL-3.0인 [Rapfi](https://github.com/dhbloo/rapfi)의 코드를 고치는 패치라서 GPL-3.0을 따른다.
