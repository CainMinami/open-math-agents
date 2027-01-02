-- corrects: oeis-a019319
import Mathlib

/-!
# A019319 : Number of possible chess diagrams after n plies

Source: https://oeis.org/A019319
Credit: @pankajarm

## The entry
Name: `Number of possible chess diagrams after n plies.` Offset 0, data 1, 20, 400, 5362, 71852, 815677, ...
Comment: `Definition: position = position with castling and en passant information, diagram = position without castling
and en passant information.`
Comment (M. F. Hasler, Feb 15 2008): `Even though the sequence may be infinite (if none of the rules for draw is ever
invoked by any of the players), the sequence becomes constant from a given rank n on, since it is increasing (I
conjecture - even though some positions available at the n-th move might not be available on the (1+n)-th move) and
bounded, thus it has a limit. The challenge is now to find this limit (or at least nontrivial upper bounds) and the
rank from which on the sequence becomes constant.`

## What is stated
This is a PARTIAL result towards Hasler's claim that the sequence becomes constant: it is proved to become periodic with
period 4. The file defines the rules of chess and, from them, the set `diagrams n` of all diagrams that can stand on
the board after exactly `n` plies from the initial position, and `a n`, the number of these diagrams. The theorem says:
* `a 0 = 1` and `a 1 = 20`, as in the entry;
* for every `n`, each diagram possible after `n` plies is also possible after `n + 4` plies;
* there is an `N` such that for all `n >= N` the diagrams possible after `n + 4` plies are exactly those possible after
  `n` plies, and so `a (n + 4) = a n`.
So each of the four subsequences `a(4k)`, `a(4k+1)`, `a(4k+2)`, `a(4k+3)` is nondecreasing and becomes constant.
Conventions: as in Hasler's comment no draw rule is ever applied (repetition, 50 or 75 moves, dead position,
agreement), and nobody resigns; a game ends only by checkmate or stalemate, when there is no legal move. Castling
rights and the en passant square are part of a position but not of a diagram.
Not covered: whether the four eventual values are equal, that is, whether the sequence itself becomes constant; that it
increases at every step; the value of the limits; any explicit `N`. Nothing is said about play under the 75-move rule
mentioned in the entry's later comment, under which the sequence is finite.

## How it is settled
The knight moves Nf3 Nf6 Ng1 Ng8 lead from the initial position back to it, castling rights included, in 4 plies. Hence
every position possible after `n` plies is possible after `n + 4`. There are finitely many positions, so each of the
four increasing chains of sets becomes constant. This is Hasler's argument (increasing and bounded), with the step 4,
for which monotonicity can be proved, in place of the step 1.
The definitions of the rules were also run as a program, outside the proof: they give 1, 20, 400, 5362, 71852 diagrams
for n = 0, ..., 4, as in the entry, and the usual published move counts for three standard test positions (with
castling, promotion and en passant) to depth 3 or 4. Only the first two values are part of the theorem.

## Earlier work
The parent statement defined the sequence as a table of 12 values continued by a constant, so that being eventually
constant held by definition and nothing was said about chess. Air-crypto reported this in review issue 172704;
jswiergo, sturdy4days and CydeWeys confirmed or commented. The argument here is elementary.
-/

namespace OMA.S_oeis_a019319_c2

/-- The six kinds of chessmen. -/
inductive Kind
  | king | queen | rook | bishop | knight | pawn
  deriving DecidableEq

/-- A square `(file, rank)`, both counted from 0, so `(4, 0)` is e1 and `(0, 7)` is a8. -/
abbrev Sq := Fin 8 × Fin 8

/-- A diagram: what stands on each square. The colour is `true` for White, `false` for Black. -/
abbrev Diagram := Sq → Option (Bool × Kind)

/-- A position: the diagram, the side to move, the castling rights `castle colour kingside`, and the square
passed over by a pawn that has just made a double step (if the last move was one). -/
structure Pos where
  board : Diagram
  turn : Bool
  castle : Bool → Bool → Bool
  ep : Option Sq
  deriving DecidableEq

/-- The square reached from `s` by going `d.1` files and `d.2` ranks, if it is on the board. -/
def shift (s : Sq) (d : ℤ × ℤ) : Option Sq :=
  let f := (s.1.val : ℤ) + d.1
  let r := (s.2.val : ℤ) + d.2
  if h : (0 ≤ f ∧ f < 8) ∧ (0 ≤ r ∧ r < 8) then
    some (⟨f.toNat, by omega⟩, ⟨r.toNat, by omega⟩)
  else none

/-- The squares met when going from `s` in direction `d` for at most `k` steps, up to and including the
first occupied square. -/
def ray (b : Diagram) (d : ℤ × ℤ) : ℕ → Sq → List Sq
  | 0, _ => []
  | k + 1, s =>
    match shift s d with
    | none => []
    | some t => if b t = none then t :: ray b d k t else [t]

/-- The four directions of a rook. -/
def straight : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The four directions of a bishop. -/
def diagonal : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- The eight jumps of a knight. -/
def jumps : List (ℤ × ℤ) :=
  [(1, 2), (2, 1), (2, -1), (1, -2), (-1, -2), (-2, -1), (-2, 1), (-1, 2)]

/-- The direction in which the pawns of colour `c` advance. -/
def up (c : Bool) : ℤ := if c then 1 else -1

/-- The squares attacked by a man of colour `c` and kind `k` standing on `s`. -/
def attacks (b : Diagram) (c : Bool) (k : Kind) (s : Sq) : List Sq :=
  match k with
  | .king => (straight ++ diagonal).flatMap fun d => ray b d 1 s
  | .queen => (straight ++ diagonal).flatMap fun d => ray b d 7 s
  | .rook => straight.flatMap fun d => ray b d 7 s
  | .bishop => diagonal.flatMap fun d => ray b d 7 s
  | .knight => jumps.flatMap fun d => ray b d 1 s
  | .pawn => [((1 : ℤ), up c), (-1, up c)].flatMap fun d => ray b d 1 s

/-- All 64 squares. -/
def squares : List Sq := (List.finRange 8).flatMap fun f => (List.finRange 8).map fun r => (f, r)

/-- Is the square `t` attacked by some man of colour `c`? -/
def attacked (b : Diagram) (c : Bool) (t : Sq) : Bool :=
  squares.any fun s =>
    match b s with
    | none => false
    | some (c', k) => c' == c && (attacks b c k s).contains t

/-- Is the king of colour `c` in check? -/
def inCheck (b : Diagram) (c : Bool) : Bool :=
  squares.any fun s => b s == some (c, Kind.king) && attacked b (!c) s

/-- The home rank of colour `c`. -/
def home (c : Bool) : Fin 8 := if c then 0 else 7

/-- The diagram after the man on `s` has gone to `t` and stands there as `m`. -/
def put (b : Diagram) (s t : Sq) (m : Bool × Kind) : Diagram :=
  fun x => if x = t then some m else if x = s then none else b x

/-- The castling rights that remain after a move from `s` to `t`: a right is lost when its king or its rook
leaves the home square or when that rook is captured there. -/
def rights (p : Pos) (s t : Sq) : Bool → Bool → Bool := fun c side =>
  let k : Sq := (4, home c)
  let r : Sq := (if side then 7 else 0, home c)
  p.castle c side && !(s == k || t == k || s == r || t == r)

/-- The moves of the king, queen, rooks, bishops and knights (castling apart): go to an attacked square that
is empty or holds an enemy man. King safety is tested later. -/
def pieceMoves (p : Pos) (k : Kind) (s : Sq) : List Pos :=
  ((attacks p.board p.turn k s).filter fun t => (p.board t).map Prod.fst != some p.turn).map fun t =>
    { board := put p.board s t (p.turn, k), turn := !p.turn, castle := rights p s t, ep := none }

/-- The kinds as which a pawn may stand on `t` after moving there: a promotion on the last rank. -/
def becomes (c : Bool) (t : Sq) : List Kind :=
  if t.2 = home (!c) then [.queen, .rook, .bishop, .knight] else [.pawn]

/-- The moves of a pawn on `s`: one step, two steps from its initial square, a diagonal capture, and a
capture en passant. King safety is tested later. -/
def pawnMoves (p : Pos) (s : Sq) : List Pos :=
  let c := p.turn
  let go : Sq → List Pos := fun t => (becomes c t).map fun k =>
    { board := put p.board s t (c, k), turn := !c, castle := rights p s t, ep := none }
  let forward : List Pos :=
    match shift s (0, up c) with
    | none => []
    | some t =>
      if p.board t = none then
        go t ++
          (if (s.2.val : ℤ) = (home c).val + up c then
            match shift t (0, up c) with
            | none => []
            | some u =>
              if p.board u = none then
                [{ board := put p.board s u (c, .pawn), turn := !c, castle := p.castle, ep := some t }]
              else []
          else [])
      else []
  let captures : List Pos := (attacks p.board c .pawn s).flatMap fun t =>
    if (p.board t).map Prod.fst = some (!c) then go t
    else if p.ep = some t then
      [{ board := fun x => if x = (t.1, s.2) then none else put p.board s t (c, .pawn) x,
         turn := !c, castle := p.castle, ep := none }]
    else []
  forward ++ captures

/-- Castling to the given side: the right is still there, the squares between king and rook are empty, and the
king is not in check and does not pass over an attacked square. -/
def castlings (p : Pos) (side : Bool) : List Pos :=
  let c := p.turn
  let h := home c
  let rookFrom : Sq := (if side then 7 else 0, h)
  let rookTo : Sq := (if side then 5 else 3, h)
  let kingTo : Sq := (if side then 6 else 2, h)
  let between : List (Fin 8) := if side then [5, 6] else [1, 2, 3]
  if p.castle c side ∧ (∀ f ∈ between, p.board (f, h) = none) ∧
      attacked p.board (!c) (4, h) = false ∧ attacked p.board (!c) rookTo = false then
    [{ board := put (put p.board (4, h) kingTo (c, .king)) rookFrom rookTo (c, .rook),
       turn := !c, castle := rights p (4, h) kingTo, ep := none }]
  else []

/-- All positions that arise from `p` by one legal move (one ply): the mover's king is not left in check.
There are none after checkmate or stalemate. -/
def next (p : Pos) : List Pos :=
  ((squares.flatMap fun s =>
      match p.board s with
      | none => []
      | some (c, k) =>
        if c = p.turn then (if k = .pawn then pawnMoves p s else pieceMoves p k s) else []) ++
    castlings p true ++ castlings p false).filter fun q => !inCheck q.board p.turn

/-- The men on the first rank, file by file. -/
def officers : Fin 8 → Kind :=
  ![.rook, .knight, .bishop, .queen, .king, .bishop, .knight, .rook]

/-- The initial position of chess. -/
def start : Pos where
  board := fun s =>
    if s.2 = 0 then some (true, officers s.1)
    else if s.2 = 1 then some (true, .pawn)
    else if s.2 = 6 then some (false, .pawn)
    else if s.2 = 7 then some (false, officers s.1)
    else none
  turn := true
  castle := fun _ _ => true
  ep := none

/-- The set of positions that can arise after exactly `n` plies. -/
def positions : ℕ → Finset Pos
  | 0 => {start}
  | n + 1 => (positions n).biUnion fun p => (next p).toFinset

/-- The set of diagrams that can arise after exactly `n` plies. -/
def diagrams (n : ℕ) : Finset Diagram := (positions n).image Pos.board

/-- A019319: the number of possible chess diagrams after `n` plies. -/
def a (n : ℕ) : ℕ := (diagrams n).card

theorem main :
    (a 0 = 1 ∧ a 1 = 20) ∧
    (∀ n : ℕ, diagrams n ⊆ diagrams (n + 4)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → diagrams (n + 4) = diagrams n ∧ a (n + 4) = a n) := by
  sorry

end OMA.S_oeis_a019319_c2
