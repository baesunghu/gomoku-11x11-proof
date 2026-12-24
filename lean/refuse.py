"""Does Lean refuse wrong lists? Spoils a correct list in six ways and lets Lean check each copy, and the correct one.

    python3 lists.py && lake build Gomoku   first
    python3 refuse.py [a1]                  then this; about half a minute for each copy of a1

The six ways: one move changed in the first, a middle or the last tenth of the list; one move left out; the last 1000 moves
left out; the correct list with the claim that one stone less is enough. The changes are the same in every run. All six
must be refused. (If you try other lists: a changed move may happen to win as well, and then Lean is right to accept.)
"""
import os, random, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

os.chdir(os.path.dirname(os.path.abspath(__file__)))
name = sys.argv[1] if len(sys.argv) > 1 else 'a1'
jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
text = open(f'Lists/F5_{name}.lean').read()
good = open(f'moves/f5-{name}.moves', 'rb').read()
stones, size, rng = int(re.search(r'Won (\d+)', text).group(1)), len(good), random.Random(5)


def spoiled():
    yield 'right', 'the correct list', good, stones
    for part, start in (('first', 0), ('middle', size // 2), ('last', size - size // 10)):
        data = bytearray(good)
        i = start + rng.randrange(size // 10)
        data[i] = (data[i] + 1 + rng.randrange(119)) % 121
        yield part, f'move {i} of {size} changed', bytes(data), stones
    i = rng.randrange(size)
    yield 'gap', f'move {i} of {size} left out', good[:i] + good[i + 1:], stones
    yield 'cut', f'the last 1000 of {size} moves left out', good[:-1000], stones
    yield 'stones', f'the correct list, but {stones - 1} stones instead of {stones}', good, stones - 1


def run(case):
    kind, what, data, limit = case
    folder = f'.lake/refuse/{kind}'
    shutil.rmtree(folder, ignore_errors=True)
    os.makedirs(folder)
    open(f'{folder}/list.moves', 'wb').write(data)
    lean = re.sub(r'include_str "[^"]*"', 'include_str "list.moves"', text)
    open(f'{folder}/Test.lean', 'w').write(re.sub(r'Won \d+', f'Won {limit}', lean))
    r = subprocess.run(['lake', 'lean', f'{folder}/Test.lean'], capture_output=True, text=True)
    out = ' '.join((r.stdout + r.stderr).split())
    refused = r.returncode != 0 and 'is false' in out and 'accepts' in out
    verdict = 'refused' if refused else 'accepted' if r.returncode == 0 else 'another error: ' + out[:400]
    print(f'{what}: {verdict}', flush=True)
    return refused == (kind != 'right') and (refused or r.returncode == 0)


with ThreadPoolExecutor(jobs) as pool:
    results = list(pool.map(run, spoiled()))
print('all as it should be' if all(results) else 'SOMETHING IS WRONG')
sys.exit(not all(results))
