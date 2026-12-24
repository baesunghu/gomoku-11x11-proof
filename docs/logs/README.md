# GitHub 컴퓨터의 실행 기록

이 저장소의 파일만 가지고 GitHub의 컴퓨터가 증명을 확인한 기록이다. GitHub은 자세한 기록을 약 90일 뒤에 지운다. 그 뒤에도 볼 수 있게 원본을 고치지 않고 그대로 넣어 두었다. 지워지기 전에는 아래 링크에서 GitHub의 것과 비교할 수 있다.

*In English:* these are the unchanged logs of the checks on computers of GitHub, which deletes its own copies after about 90 days.

| 파일 | 확인한 것 | 실행 | 커밋 |
|---|---|---|---|
| `first_coq_8.18.txt`, `first_rocq_9.3.1.txt`, `first_lean_4.txt` | 증명 전체를 Coq 8.18, Rocq 9.3.1, Lean 4로. 망가뜨린 목록을 거절하는지도 보았다(Coq 8.18과 Lean) | [51606134215](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51606134215) | `b631ba3` |
| `second_coq_8.18.txt`, `second_rocq_9.3.1.txt`, `second_lean_4.txt` | 같은 것을 한 번 더 | [51620313444](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51620313444) | `86383a6` |
| `native_coq_8.20.1.txt`, `native_rocq_9.3.1.txt` | 증명 전체를 Coq의 다른 계산 방법(기계어)으로 | [51621224578](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51621224578) | `e0b4e9c` |
| `rocqchk_9.3.1.txt` | 컴파일된 파일을 Rocq에 딸린 별도의 검사기로 | 위와 같음 | `e0b4e9c` |
| `plain_kernel_coq_8.18.txt` | 목록마다 뽑은 작은 국면을 Coq의 빠른 계산 장치 없이 | [51632471230](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51632471230) | `8058a82` |
| `rules.txt` | Coq와 Lean에 적힌 규칙을 단순한 프로그램, 엔진의 기보와 비교 | 위와 같음 | `8058a82` |
| `certificates_linux.txt` | 수첩에서 증명서 65개를 다시 만들어 C++와 Python으로 채점 | 위와 같음 | `8058a82` |
| `certificates_windows.txt` | 같은 것을 Windows에서, 마이크로소프트의 컴파일러로 | [51621701303](https://github.com/baesunghu/gomoku-11x11-proof/actions/runs/51621701303) | `b6e1676` |

줄마다 앞에 붙은 것은 세계 표준시로 적은 시각이다.
