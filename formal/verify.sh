#!/bin/bash
# Lets Coq (new name: Rocq) check everything. At the end it prints what the theorems assume and stops with an error if there is
# anything but Coq's primitive integers and arrays. Tested with Coq 8.18 (Ubuntu 24.04: apt install coq) and with Rocq 9.3.1.
#   ./verify.sh                 the main theorem: White's 65 replies to 1.f5 (the lists f5-*), then Main.v and Larger.v
#   ./verify.sh centre          what is known about 1.f6: the lists f6-*, then Centre.v
#   ./verify.sh f5-a1 f6-b1     only these lists; the names are explained in moves.py
#   JOBS=8 ./verify.sh          number of parallel runs (default: number of cores); each needs 0.5 to 1 GB of memory
set -eo pipefail
cd "$(dirname "$0")"
if command -v coqc > /dev/null; then coqc=coqc; else coqc="rocq c"; fi; export coqc
coq() { $coqc -q -w -deprecated -R . "" "$@"; }
one() {
    local t=$SECONDS f=${1//-/_}
    local what=$(sed -n '1s/^(\* \(.*\)\. Here Coq.*/\1/p' "build/Won_$f.v")          # its first line says what it proves
    coq build/Moves_$f.v && coq build/Won_$f.v && echo "$what: checked by Coq in $((SECONDS - t)) s" || { echo "$1: FAILED"; exit 255; }
}
export -f coq one
all() { (cd moves && ls -S $1-*.xz | sed 's/\.xz$//'); }                                 # the longest first
case "$*" in
    "") lists=$(all f5); last="Main Larger" ;;
    centre) lists=$(all f6); last=Centre ;;
    *) lists=$*; last= ;;
esac
for f in Game Value Examples SmallBoards Bits Symmetry Checker Position; do echo "$f.v"; coq $f.v; done
python3 moves.py unpack $lists
printf '%s\n' $lists | xargs -P "${JOBS:-$(nproc)}" -I{} bash -c 'one {}'
if [ -n "$last" ]; then
    for f in $last; do echo "== $f.v"; coq $f.v; done | tee build/assumptions.txt
    # Every assumption begins a line. The library has two sets of names for them, the first is that of Coq 8.18.
    others=$(grep '^[A-Za-z]' build/assumptions.txt | grep -Ev '^(Axioms:|(PrimInt63|Uint63|PArray)\.|(Uint63Axioms|PrimArray|ArrayAxioms)\.)' || true)
    if [ -n "$others" ]; then echo "UNEXPECTED ASSUMPTIONS:"; echo "$others"; exit 1; fi
    echo "${last// / and }: accepted. The theorems assume the primitive integers and arrays of Coq and nothing else."
fi
