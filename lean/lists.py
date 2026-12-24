"""Prepares the 65 lists of moves for Lean: unpacks ../formal/moves/f5-*.xz (the same lists that Coq reads) into moves/ and
writes one small Lean file for each list, which lets Lean run the checker on it. Nothing here has to be trusted: Lean checks
what the files claim.

    python3 lists.py            all lists
    python3 lists.py a1 b7      only these; Main.lean needs all of them
"""
import lzma, os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
source = os.path.join(here, '..', 'formal', 'moves')
names = [f'{column}{row}' for column in 'abcdef' for row in range(1, 12) if (column, row) != ('f', 5)]
number = lambda name: 11 * (int(name[1:]) - 1) + 'abcdef'.index(name[0])


def write(path, text):
    """leaves a file alone that is already right, so that Lean does not check it again"""
    path = os.path.join(here, path)
    old = open(path, newline='').read() if os.path.exists(path) else None
    if old != text:
        with open(path, 'w', newline='\n') as f:
            f.write(text)


def main():
    chosen = sys.argv[1:] or names
    if not set(chosen) <= set(names):
        sys.exit('unknown: ' + ' '.join(sorted(set(chosen) - set(names))))
    stones = dict(re.findall(r'^f5-(\w+): (\d+)$', open(os.path.join(source, 'stones.txt')).read(), re.M))
    for folder in ('moves', 'Lists'):
        os.makedirs(os.path.join(here, folder), exist_ok=True)
    for n in chosen:
        data = lzma.open(os.path.join(source, f'f5-{n}.xz')).read()
        path = os.path.join(here, 'moves', f'f5-{n}.moves')
        if not os.path.exists(path) or open(path, 'rb').read() != data:
            with open(path, 'wb') as f:
                f.write(data)
        write(f'Lists/F5_{n}.lean', f'''import Gomoku.Won
namespace Gomoku.Lists

/-- Black's moves after 1.f5 {n}: {len(data)} positions, one byte each. -/
def moves_{n} : String := include_str "../moves/f5-{n}.moves"
theorem {n} : Won {stones[n]} {number(n)} := .of_list moves_{n} (by native_decide)

end Gomoku.Lists
''')
    if chosen != names:
        return
    most = max(int(s) for n, s in stones.items() if n in names)
    write('Lists.lean', '\n'.join(f'import Lists.F5_{n}' for n in names) + f'''
namespace Gomoku.Lists

/-- The cells of White's replies for which Lean has run the checker: the columns a to f without f5. -/
def cells : List Nat := [{', '.join(str(number(n)) for n in names)}]

theorem all : ∀ r ∈ cells, Won {most} r := by
  unfold cells
  refine {' <| '.join(f'List.forall_mem_cons.mpr <| .intro ({n}.mono (by decide))' for n in names)} <| by simp

end Gomoku.Lists
''')
    print(f'{len(names)} lists prepared. Now: lake build')


main()
