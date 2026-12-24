"""Draws the two figures of the 11x11 report as SVG.

    python tools/figure.py answers out.svg "books/11x11/f5/*.book" f5     Black's answer to every reply of White to 1.f5
    python tools/figure.py game out.svg f5 a1 e6 f7 ...                   a finished game (formal/export.cpp prints the longest one)

The second one checks the rules on the way: every cell is free, and the first five in a row comes with the last move.
"""
import glob, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rapfi import Board

what, out, *rest = sys.argv[1:]
N, STEP, X, Y = 11, 46, 60, 62; b = Board(N); W, H = X + STEP * (N - 1) + 44, Y + STEP * (N - 1) + 44
INK, WOOD, LINE = "#15120d", "#f3c766", "#4a3208"
at = lambda c: (X + STEP * (c % N), Y + STEP * (c // N))
text = lambda x, y, t, size=14, fill=INK, side="middle": f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{side}" fill="{fill}">{t}</text>'

svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       "font-family=\"'Noto Sans KR','Malgun Gothic','Apple SD Gothic Neo',sans-serif\">",
       f'<rect width="{W}" height="{H}" fill="#ffffff"/>', f'<rect x="{X - 31}" y="{Y - 31}" width="{STEP * N + 16}" height="{STEP * N + 16}" rx="6" fill="{WOOD}"/>']
for i in range(N):
    x, y = X + STEP * i, Y + STEP * i; w = 1.8 if i in (0, N - 1) else 1
    svg.append(f'<path d="M{X} {y}H{X + STEP * (N - 1)}M{x} {Y}V{Y + STEP * (N - 1)}" stroke="{LINE}" stroke-width="{w}" fill="none"/>')
    svg += [text(x, Y - 38, chr(97 + i)), text(X - 37, y + 5, i + 1, side="end")]
def stone(c, number, black):
    x, y = at(c); svg.append(f'<circle cx="{x}" cy="{y}" r="19" fill="{INK if black else "#ffffff"}" stroke="{INK}" stroke-width="1.2"/>')
    svg.append(text(x, y + 5, number, fill="#ffffff" if black else INK))

if what == "answers":
    pattern, *moves = rest; line = [b.cell(m) for m in moves]; answer = {}
    mirror = lambda c: c // N * N + N - 1 - c % N; symmetric = all(mirror(c) == c for c in line)
    for f in glob.glob(pattern):
        data = open(f, "rb").read(); i = data.index(b"\ndata\n") + 6; book = {data[j:j + 32]: data[j + 32] for j in range(i, len(data), 33)}
        for r in set(range(N * N)) - set(line) - set(answer):
            k, turn = b.key(line + [r])
            if k in book: answer[r] = b.INV[turn][book[k]]
    if symmetric:
        for r, m in list(answer.items()): answer.setdefault(mirror(r), mirror(m))
    missing = [b.name(c) for c in range(N * N) if c not in line and c not in answer]; print(len(answer), "replies with an answer; none for:", *missing)
    for i, c in enumerate(line): stone(c, i + 1, i % 2 == 0)
    for r, m in answer.items():
        x, y = at(r); svg += [f'<rect x="{x - 16}" y="{y - 11}" width="32" height="22" rx="4" fill="{WOOD}"/>', text(x, y + 5, b.name(m), 15)]
else:
    colour, five = {}, []
    for i, m in enumerate(rest):
        c = b.cell(m); assert c not in colour and not five, (i + 1, m); colour[c] = i % 2
        for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
            row = [c]
            for s in (1, -1):
                r, q = c // N + s * dr, c % N + s * dc
                while 0 <= r < N and 0 <= q < N and colour.get(r * N + q) == i % 2: row.append(r * N + q); r, q = r + s * dr, q + s * dc
            if len(row) >= 5: five = row
    assert five, "nobody has five in a row"; print(len(rest), "moves,", "black" if len(rest) % 2 else "white", "wins with", *map(b.name, sorted(five)))
    for i, m in enumerate(rest): stone(b.cell(m), i + 1, i % 2 == 0)
    for c in five: x, y = at(c); svg.append(f'<circle cx="{x}" cy="{y}" r="21" fill="none" stroke="#d1341f" stroke-width="3"/>')
open(out, "w", encoding="utf-8").write("\n".join(svg) + "\n</svg>\n")
