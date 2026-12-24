# Coq 자체의 버그는 괜찮은가

증명 검사 프로그램도 프로그램이라 버그가 있다. Coq 개발팀은 "거짓을 증명할 수 있게 만드는 버그"를 찾을 때마다 [목록](https://github.com/rocq-prover/rocq/blob/master/dev/doc/critical-bugs.md)에 적어 공개한다.
이 문서는 최신판 Rocq 9.3.1에 들어 있는 목록(`dev/doc/critical-bugs.md`, 모두 109개)을 이 증명의 파일과 하나씩 대조한 것이다.

- **우리가 쓴 두 버전에 해당하는 것**: Coq 8.18.0에 46개, Rocq 9.3.1에 8개.
- **결론**: 이 증명이 건드리는 것은 찾지 못했다. 8.18.0에만 있는 버그는, 그 버그를 고친 9.3.1이 같은 파일을 전부 다시 통과시켰으므로 한 번 더 걸러졌다.
- **가상 기계**: 큰 계산을 맡은 이 장치에 아직 모르는 버그가 있을까 봐 따로 시험했다. 65가지 목록에서 뽑은 작은 국면들과 `f5-a10`의 목록 전체를 가상 기계 없이 핵심부의 계산만으로 확인했고, 답이 모두 같았다(`../tests/test_kernel.py`).
- **한계**: 목록을 읽고 대조한 것이지 증명은 아니다. 아직 아무도 모르는 버그는 이 방법으로 걸러지지 않는다. 그래서 Coq와 상관없는 확인이 따로 있는 것이 중요하다. 같은 정리를 [Lean](../lean/README.md)으로 따로 증명했고, C++와 Python 채점기도 있다.

## 이 증명이 쓰는 것과 쓰지 않는 것

- 재귀 함수는 15개다. 모두 자연수나 리스트가 한 단계씩 줄어드는 단순한 꼴이다. 함수 안에 숨은 재귀, 서로를 부르는 재귀, 끝나지 않는 재귀(cofix)는 없다.
- 직접 만든 모듈, 펑터, 공리가 없다. 우주 다형성, SProp, 원시 레코드도 쓰지 않는다. 검사를 끄는 옵션(`Unset ...`)도 없다.
- 큰 계산은 모두 변수가 없는 식 하나를 가상 기계(`vm_compute`)로 계산해서 `true`가 나오는지 보는 것이다. `native_compute`와 실수(float)는 쓰지 않는다. `native_compute`는 `native.py`로 따로 한 번 더 확인할 때만 쓴다.
- 기계어 정수 연산은 더하기, 빼기, 곱하기, 비트 연산(and, or, xor, 좌우 밀기), 크기 비교, 끝자리 0 세기만 쓴다. 정리가 의지하는 연산의 목록은 `RESULT.txt`에 있다.
- 배열은 정수만 담는다. 가장 긴 배열은 233,024칸이다.

## 8.18.0에 해당하는 46개

| 종류 | 개수 | 왜 상관이 없나 |
|---|---|---|
| 모듈과 펑터 | 11 | 모듈이나 펑터를 만들지 않고, 검사를 끄는 옵션도 쓰지 않는다 |
| 우주 다형성, SProp, 원시 레코드 | 11 | 쓰지 않는다. 우주 다형적인 것은 라이브러리의 배열 타입뿐이고 언제나 `array int`나 그와 비슷한 구체적인 타입으로 쓴다 |
| 재귀 함수의 종료 검사 | 7 | 여러 겹의 재귀나 공귀납에서 생기는 문제다. 여기의 재귀는 단순하고, 검사가 더 엄격해진 9.3.1도 통과했다 |
| 기계어 정수와 배열 | 4 | `addmuldiv`와 `asr`은 쓰지 않는다. 배열은 한도(4,194,304칸)보다 훨씬 짧고, 배열 안에 변수가 없다 |
| 가상 기계 | 4 | 인수가 아주 많은 함수, 서로를 부르는 재귀, 경우가 246가지 이상인 타입에서만 생긴다. 하나도 없다 |
| 문맥 속의 변환(lazy) | 1 | 쓰는 기능만 보아서는 상관없다고 말할 수 없는 유일한 항목이다. 9.3.1에서 고쳐졌고, 9.3.1도 모든 파일을 통과시켰다 |
| `native_compute` | 4 | 증명에는 쓰지 않는다. `native.py`로 따로 확인할 때는 쓰지만, 버그가 생기는 조건(상수 배열을 고치기, 실수, 변수가 남은 계산, OCaml로 옮기면 겹치는 이름)이 없다. 목록 하나(`f5-a10`)에서 생긴 OCaml 코드를 열어 보고 확인했다. 네 개가 모두 고쳐진 9.3.1로도 65개를 모두 확인했다 |
| 그 밖 | 4 | `Proof using`, 집합 라이브러리의 공리, 일부러 조작한 `.vo` 파일에 관한 것이다. 쓰지 않는다 |

## 9.3.1에 아직 남아 있는 8개

| 버그(목록의 제목) | 왜 상관이 없나 |
|---|---|
| buffer overflow on large records and closures | 인수가 아주 많거나 `let`이 수백 겹인 식이 없다 |
| memory corruption by evaluating on ill-typed terms | 타입이 맞지 않는 식을 만드는 전술을 쓰지 않는다. `vm_cast_no_check`는 확인을 건너뛰는 것이 아니라 `Qed`에서 한 번만 하게 하는 것이다 |
| Print Assumptions + Parameter Inline fails to report some inconsistent flags | 펑터가 없다 |
| Print Assumptions does not report Unset Universe Checking used during functor application | 펑터도 없고 그 옵션도 쓰지 않는다 |
| VM conversion entered a mutual fixpoint with the block's last component | 서로를 부르는 재귀가 없다 |
| VM conversion of stuck matches shifted the arguments of constructors with extended tags | 경우가 246가지 이상인 타입이 없다 |
| coqchk checks too little about primitive declarations | 별도의 검사기 `coqchk`에만 해당하고, 조작한 파일이 있어야 한다 |
| rocqchk trusts the serialized VM bytecode segment | 위와 같다. `recheck.py`는 직접 컴파일한 파일에만 쓰면 된다 |
