/-
The checker: a program that plays out Black's strategy against every reply of White. `Gomoku/Sound.lean` proves that Black
can force a win whenever it accepts.

It is the program of `formal/Checker.v`, step by step, and reads the same lists of moves: one byte for each position in
which it needs a move of Black. The moves are only suggestions; with a wrong one the checker refuses. Replies that lose to a
series of fours are recognised by `replay`, positions that have been shown to be won are remembered. All programs count how
many stones Black may still use: `n`.
-/
import Std.Data.HashMap
import Gomoku.Cells
namespace Gomoku
open Cells

/-! ## The board as two sets of cells -/

def number (c : Cell) : Nat := (11 * c.1 + c.2).toNat
def cellOf (i : Nat) : Cell := ((i / 11 : Nat), (i % 11 : Nat))

/-- The five cells of a row, as a set. -/
def rowFrom (c d : Cell) : Cells := none |>.put (number (along c d 0)) |>.put (number (along c d 1)) |>.put (number (along c d 2))
  |>.put (number (along c d 3)) |>.put (number (along c d 4))

/-- Where rows of five begin, and their directions. -/
def starts : List (Cell × Cell) :=
  (List.range 121).flatMap fun i => (directions.filter fun d => OnBoard (along (cellOf i) d 4)).map fun d => (cellOf i, d)

/-- All rows of five cells: 252 sets. -/
def rows : List Cells := starts.map fun p => rowFrom p.1 p.2

/-- The rows through each cell. -/
def through : Array (List Cells) := Array.ofFn (n := 121) fun i => rows.filter fun w => w.has i

@[inline] def rowsAt (i : Nat) : List Cells := through.getD i []

/-! ## Fours -/

/-- The only cell of a set; 255 if the set is empty or has more than one cell. -/
@[inline] def one (s : Cells) : Nat :=
  if s.hi == 0 then
    let i := s.lo.log2.toNat
    if s.lo == 1 <<< i.toUInt64 then i else 255
  else if s.lo == 0 then
    let i := s.hi.log2.toNat
    if s.hi == 1 <<< i.toUInt64 then i + 64 else 255
  else 255

/-- Cells with which a side completes a row out of `l`. `s`: the side's stones, `o`: the stones of the other side.
Result 255: none, 254: at least two different cells, otherwise the only one. -/
def holes (s o : Cells) : List Cells → Nat → Nat
  | [], acc => acc
  | w :: r, acc =>
    if w.disjoint o then
      let h := one (w.diff s)
      if h == 255 then holes s o r acc
      else if acc == 255 || acc == h then holes s o r h
      else 254
    else holes s o r acc

/-- The same for the rows through `x`. -/
def holesAt (x : Nat) (s o : Cells) : Nat := holes s o (rowsAt x) 255

/-- May Black (stones `a`) put a stone on `x`, without letting White (stones `d`) complete five? `must`: the cell where White
threatens to do that, 255 if there is none. Black needs this stone and at least one more. -/
@[inline] def allowed (n : Nat) (a d : Cells) (must x : Nat) : Bool :=
  Nat.blt 1 n && Nat.blt x 121 && !a.has x && !d.has x && (must == 255 || must == x)

/-- Black, to move, plays the moves of the list one after the other. Each has to make a four, which White has to stop.
`true`: he gets two fours at once, and five in a row with at most `n` stones. -/
def replay : List Nat → Nat → Cells → Cells → Nat → Bool
  | [], _, _, _, _ => false
  | x :: rest, n, a, d, must =>
    if allowed n a d must x then
      let b := a.put x
      let h := holesAt x b d
      if h == 254 then true
      else if h == 255 then false
      else
        let e := d.put h
        let mu := holesAt h e b
        if mu == 254 then false else replay rest (n - 1) b e mu
    else false

/-! ## Search for such a series of fours. Its result goes through `replay`, so nothing about it has to be proved. -/

@[inline] def rest (x : UInt64) : UInt64 := x &&& (x - 1)
@[inline] def lowest (x : UInt64) : Nat := (x &&& (0 - x)).log2.toNat

/-- Has the set exactly two cells? -/
@[inline] def isTwo (s : Cells) : Bool :=
  if s.hi == 0 then rest s.lo != 0 && rest (rest s.lo) == 0
  else if s.lo == 0 then rest s.hi != 0 && rest (rest s.hi) == 0
  else rest s.lo == 0 && rest s.hi == 0
@[inline] def lower (s : Cells) : Nat := if s.lo == 0 then lowest s.hi + 64 else lowest s.lo
@[inline] def upper (s : Cells) : Nat := if s.hi == 0 then s.lo.log2.toNat else s.hi.log2.toNat + 64

/-- Rows out of the list where Black has three stones and White none. -/
def threes (a d : Cells) : List Cells → List Cells
  | [] => []
  | w :: r => if w.disjoint d && isTwo (w.diff a) then w :: threes a d r else threes a d r

/-- Rows through a new black stone that makes a four with hole `h`: `none` if there is a second four, else the new threes. -/
def scan (a d : Cells) (h : Nat) : List Cells → Option (List Cells)
  | [] => some []
  | w :: r =>
    if w.disjoint d then
      let y := w.diff a
      let z := one y
      if z == 255 then
        if isTwo y then match scan a d h r with
          | .none => .none
          | some l => some (w :: l)
        else scan a d h r
      else if z == h then scan a d h r else .none
    else scan a d h r

/-- Fours that Black can make: with `now` he gets two at once; otherwise his move, White's answer and the new threes. -/
inductive Plan
  | now (x : Nat)
  | later (l : List (Nat × Nat × List Cells))

def planOf (a d : Cells) (must x h : Nat) : Plan :=
  if must == 255 || must == x then
    match scan (a.put x) d h (rowsAt x) with
    | .none => .now x
    | some l => .later [(x, h, l)]
  else .later []

def plans (a d : Cells) (must : Nat) : List Cells → Plan
  | [] => .later []
  | w :: r =>
    if w.disjoint d then
      let y := w.diff a
      if isTwo y then
        match planOf a d must (lower y) (upper y) with
        | .now x => .now x
        | .later p => match planOf a d must (upper y) (lower y) with
          | .now x => .now x
          | .later q => match plans a d must r with
            | .now x => .now x
            | .later s => .later (p ++ q ++ s)
      else plans a d must r
    else plans a d must r

abbrev Finder := Nat → Cells → Cells → Nat → List Cells → List Nat × Nat

def tryAll (rec : Finder) (a d : Cells) (l : List Cells) : List (Nat × Nat × List Cells) → Nat → List Nat × Nat
  | [], n => ([], n)
  | (x, h, new) :: ps, n =>
    let b := a.put x
    let e := d.put h
    let mu := holesAt h e b
    if mu == 254 then tryAll rec a d l ps n
    else match rec n b e mu (new ++ l) with
      | ([], n) => tryAll rec a d l ps n
      | (line, n) => (x :: line, n)

/-- First argument: depth; `n`: number of positions that may still be looked at; `l`: rows with three black stones. -/
def find : Nat → Finder
  | 0, n, _, _, _, _ => ([], n)
  | f + 1, n, a, d, must, l =>
    if n == 0 then ([], 0) else
    match plans a d must l with
    | .now x => ([x], n - 1)
    | .later ps => tryAll (find f) a d l ps (n - 1)

/-! ## The main program -/

/-- `won`: positions (Black to move) that have been shown to be won, with the number of stones that is enough; `next`: how
many suggestions are used up. -/
structure State where
  won : Std.HashMap (Cells × Cells) Nat
  next : Nat

@[inline] def State.known (st : State) (n : Nat) (a d : Cells) : Bool :=
  match st.won[(a, d)]? with
  | some k => Nat.ble k n
  | .none => false
@[inline] def State.add (st : State) (n : Nat) (a d : Cells) : State := { st with won := st.won.insert (a, d) n }

/-- The first of the lines that works, moved to the front. -/
def use (n : Nat) (b e : Cells) (mu : Nat) : List (List Nat) → List (List Nat) → Option (List (List Nat))
  | _, [] => .none
  | before, l :: r => if replay l n b e mu then some (l :: before.reverseAux r) else use n b e mu (l :: before) r

abbrev Visitor := Nat → Cells → Cells → Nat → State → Option State

/-- White answers `(b, d)` with `c`. `l`: rows with three black stones; `lines`: series of fours that worked against other
replies. -/
def reply (rec : Visitor) (n : Nat) (b d : Cells) (c : Nat) (l : List Cells) (lines : List (List Nat)) (st : State) :
    Option (List (List Nat) × State) :=
  let e := d.put c
  if st.known n b e then some (lines, st) else
  let mu := holesAt c e b
  if mu == 254 then .none else
  match use n b e mu [] lines with
  | some lines => some (lines, st)
  | .none =>
    let line := (find 40 200 b e mu l).1
    if replay line n b e mu then some ((line :: lines).take 3, st)
    else match rec n b e mu st with
      | some st => some (lines, st)
      | .none => .none

def replies (rec : Visitor) (n : Nat) (b d : Cells) (l : List Cells) : List Nat → List (List Nat) → State → Option State
  | [], _, st => some st
  | c :: cs, lines, st =>
    if b.has c || d.has c then replies rec n b d l cs lines st
    else match reply rec n b d c l lines st with
      | some (lines, st) => replies rec n b d l cs lines st
      | .none => .none

def numbers : List Nat := List.range 121

/-- One round: Black to move in `(a, d)`; `n` and `must` as in `replay`. `rec` looks at the next round. -/
def round (moves : ByteArray) (rec : Visitor) (n : Nat) (a d : Cells) (must : Nat) (st : State) : Option State :=
  let m := if h : st.next < moves.size then moves[st.next].toNat else 255
  let st := { st with next := st.next + 1 }
  if allowed n a d must m then
    let b := a.put m
    let h := holesAt m b d
    if h == 254 then some (st.add n a d) else
    let l := threes b d rows
    let after :=
      if h == 255 then
        if numbers.all fun c => b.has c || d.has c then .none     -- full board
        else replies rec (n - 1) b d l numbers [] st
      else match reply rec (n - 1) b d h l [] st with
        | some (_, st) => some st
        | .none => .none
    match after with
    | some st => some (st.add n a d)
    | .none => .none
  else .none

/-- The whole game. The number is there only because Lean wants to see that the program ends. -/
def visit (moves : ByteArray) : Nat → Visitor
  | 0 => fun _ _ _ _ _ => .none
  | f + 1 => round moves (visit moves f)

/-- A position with no cell used twice, no five of White and no four that he could complete. -/
def fine (a d : Cells) : Bool :=
  a.disjoint d && rows.all (fun w => !(w.diff d).isEmpty) && holes d a rows 255 == 255

/-- The checker accepts the list `moves` for the position `(a, d)`, Black to move and with `n` more stones at most. -/
def run (moves : ByteArray) (n : Nat) (a d : Cells) : Option State := visit moves 100 n a d 255 ⟨∅, 0⟩
def accepts (moves : String) (n : Nat) (a d : Cells) : Bool := fine a d && (run moves.toUTF8 n a d).isSome

end Gomoku
