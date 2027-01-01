-- corrects: mo-165782
import Mathlib

namespace OMA.S_mo_165782_c2

/-!
For an r-uniform hypergraph, enumerate all hyperplanes by meet-in-the-middle.
We allow arbitrary overlaps, so this includes partial linear spaces.
A signature has one bit per edge and residue modulo r - 1. Match the left
intersection size to r minus the right size, both taken modulo r - 1.

The first component counts predicate evaluations in the two filters per side.
Empty buckets stop immediately. Cartesian products occur only at matched leaves,
so every pair they emit contributes a distinct answer. This gives exponential
half-size preprocessing (up to polynomial factors) plus output costs.
The bound concerns signature tests, not elapsed time or polynomial delay.
-/

variable {P : Type} [DecidableEq P]

def subsets : List P → List (Finset P)
  | [] => [∅]
  | p :: ps =>
    let xs := subsets ps
    xs ++ xs.map (insert p)

def bits (r : ℕ) (edges : List (Finset P)) : List (Finset P × ℕ) :=
  edges.flatMap fun e => (List.range (r - 1)).map fun k => (e, k)

def leftBit (r : ℕ) (t : Finset P × ℕ) (x : Finset P) : Bool :=
  decide ((t.1 ∩ x).card % (r - 1) = t.2)

def rightBit (r : ℕ) (t : Finset P × ℕ) (y : Finset P) : Bool :=
  decide ((r - (t.1 ∩ y).card) % (r - 1) = t.2)

def search (r : ℕ) : List (Finset P × ℕ) → List (Finset P) → List (Finset P) →
    ℕ × List (Finset P × Finset P)
  | [], xs, ys => (0, xs ×ˢ ys)
  | t :: ts, xs, ys =>
    if xs.isEmpty || ys.isEmpty then (0, []) else
    let a := search r ts (xs.filter (leftBit r t)) (ys.filter (rightBit r t))
    let b := search r ts (xs.filter fun x => !(leftBit r t x))
      (ys.filter fun y => !(rightBit r t y))
    (2 * (xs.length + ys.length) + a.1 + b.1, a.2 ++ b.2)

def enumerate (r : ℕ) (points : List P) (edges : List (Finset P)) :
    ℕ × List (Finset P) :=
  let n := points.length / 2
  let z := search r (bits r edges) (subsets (points.take n)) (subsets (points.drop n))
  (z.1, z.2.map fun xy => xy.1 ∪ xy.2)

theorem main :
    ∀ (P : Type) [DecidableEq P] (r : ℕ), 4 ≤ r →
    ∀ (points : List P) (edges : List (Finset P)), points.Nodup →
    (∀ e ∈ edges, e ⊆ points.toFinset ∧ e.card = r) →
    let z := enumerate r points edges
    z.1 ≤ 2 * (edges.length * (r - 1)) *
      (2 ^ (points.length / 2) + 2 ^ (points.length - points.length / 2)) ∧
    z.2.Nodup ∧
    ∀ H : Finset P, H ∈ z.2 ↔ H ⊆ points.toFinset ∧
      ∀ e ∈ edges, (e ∩ H).card = 1 ∨ e ⊆ H := by
  sorry

end OMA.S_mo_165782_c2
