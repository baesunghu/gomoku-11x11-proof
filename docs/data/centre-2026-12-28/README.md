# 정중앙의 두 국면을 더 파 본 기록 (2026-12-28)

[`docs/CENTRE.md`](../../CENTRE.md#12월-28일에-두-시간-더-파-보았다)의 마지막 절에 쓴 숫자의 원본이다. 고치지 않고 그대로 넣었다.

*In English:* the unchanged records of a two-hour search on the two open centre positions. It did not solve them.

| 파일 | 내용 |
|---|---|
| `deep_e5-g5-e7.log`, `deep_f7-g5-e7.log` | `tools/deep.py`가 1분마다 적은 기록. 남은 일의 어림값, 흑의 좋은 수, 백이 버티는 응수 |
| `check_book.txt` | `tools/check_book.py`로 새 수첩(`books/11x11/open/centre-2026-12-28.book`)의 국면 1,289개를 채점한 기록 |
| `lines.txt` | 본문의 표에 나온 국면을 하나씩 증명서로 만들어 채점한 기록, 예전 수첩만으로 풀어 본 기록 |
| `rapfi.txt` | Rapfi에게 3초와 5분을 주고 받은 점수와 수순 |

돌린 명령은 이렇다(`rapfi`는 엔진 폴더). 두 국면을 동시에 돌렸다.

```bash
python3 tools/deep.py state/pos1 --batch build/batch11 --net net/threat.net --guide net/guide11.net --engine rapfi --engine-time 0.5 --known "books/11x11/open/pool.book books/11x11/partial/e5-g5-e7.book" --jobs 2 --hours 1.9 f6 e5 g5 e7
```

```bash
python3 tools/deep.py state/pos2 --batch build/batch11 --net net/threat.net --guide net/guide11.net --engine rapfi --engine-time 0.5 --known "books/11x11/open/pool.book books/11x11/partial/f7-g5-e7.book" --jobs 2 --hours 1.9 f6 f7 g5 e7
```
