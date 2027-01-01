-- corrects: oeis-a194271
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Both conjectures for the single diagonal in OEIS A194271

Omar E. Pol's questions are at https://oeis.org/A194271. The growth rule is
at https://oeis.org/A194270. The auxiliary sequences come from
https://oeis.org/A194441, https://oeis.org/A194443 and https://oeis.org/A010694.

Each process starts with one segment. A tip must be new in the latest round
and have exactly one incident segment. All eligible tips act simultaneously.
In the two triangular processes the back of the seed never branches. The
boundary test applies to the starting tip, so a branch may end outside.

The grid primitives adapt the A194433 and A194435 formalizations by
@julianibarz and @sturdy4days. The triangular regions follow the coordinate
models in open-math-agents PRs 262196 and 263293.
-/

namespace OMA.S_oeis_a194271_c2

abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point

/-- Order the endpoints so opposite proposals give the same undirected edge. -/
def mkEdge (u v : Point) : Edge :=
  if u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2) then (u, v) else (v, u)

def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- The other diagonal of a unit square. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- Turn 45 degrees left and right from the direction of travel. -/
def turns (d : Point) : List Point :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

def vertices (s : Finset Edge) : Finset Point :=
  s.biUnion fun e => {e.1, e.2}

def neighbors (s : Finset Edge) (p : Point) : Finset Point :=
  (s.filter fun e => e.1 = p ∨ e.2 = p).image fun e =>
    if e.1 = p then e.2 else e.1

def proposals (allowed : Point → Bool) (past now : Finset Edge) : Finset Edge :=
  (vertices now \ vertices past).biUnion fun p =>
    let ns := neighbors now p
    if ns.card = 1 ∧ allowed p = true then
      ns.biUnion fun u =>
        (turns (p.1 - u.1, p.2 - u.2)).toFinset.image fun d =>
          mkEdge p (p.1 + d.1, p.2 + d.2)
    else ∅

/-- Reject old edges and crossings with old edges before testing the new batch. -/
def free (allowed : Point → Bool) (past now : Finset Edge) : Finset Edge :=
  (proposals allowed past now).filter fun e =>
    e ∉ now ∧ ¬(isDiag e = true ∧ oppDiag e ∈ now)

/-- If two surviving diagonals would cross, reject both. Meeting at a vertex is allowed. -/
def added (allowed : Point → Bool) (past now : Finset Edge) : Finset Edge :=
  let candidates := free allowed past now
  candidates.filter fun e => ¬(isDiag e = true ∧ oppDiag e ∈ candidates)

def grow (seed : Edge) (allowed : Point → Bool) : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {seed}
  | n + 2 =>
    let now := grow seed allowed (n + 1)
    now ∪ added allowed (grow seed allowed n) now

def increment (seed : Edge) (allowed : Point → Bool) (n : ℕ) : ℕ :=
  (grow seed allowed n).card - (grow seed allowed (n - 1)).card

/-- A194271. Both ends of the initial diagonal can grow. -/
def a : ℕ → ℕ := increment (mkEdge (0, 0) (1, 1)) (fun _ => true)

/-- A194441. The wide triangle points east from the origin. -/
def wide (p : Point) : Bool := decide (p ≠ (0, 0) ∧ 2 * |p.2| ≤ p.1)

def b : ℕ → ℕ := increment (mkEdge (0, 0) (1, 0)) wide

/-- A194443. Measure the narrow triangle from the back of the seed at (-1,-1). -/
def narrow (p : Point) : Bool :=
  let u := p.1 + 1
  let v := p.2 + 1
  decide ((u, v) ≠ ((0, 0) : Point) ∧ u ≤ 2 * v ∧ v ≤ 2 * u)

def c : ℕ → ℕ := increment (mkEdge (-1, -1) (0, 0)) narrow

/-- A010694 starts with 2 at index zero. -/
def d (n : ℕ) : ℤ := if n % 2 = 0 then 2 else 4

/-- The signed identity uses integer differences because b(2) - d(3) is negative. -/
theorem main :
    (∀ k : ℕ, 3 ≤ k → a (2 ^ k + 2) = 32) ∧
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℤ) =
        4 * ((b (n - 1) : ℤ) - d n) +
        2 * ((c n : ℤ) - d (n + 1)) +
        2 * ((c (n + 2) : ℤ) - d (n + 1)) + 8) := by
  sorry

end OMA.S_oeis_a194271_c2
