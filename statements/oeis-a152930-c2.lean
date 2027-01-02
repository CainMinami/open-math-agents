-- corrects: oeis-a152930
import Mathlib

/-!
OEIS A152930, Colin Barker's two formulas.
We use the adjacency model of Schlicker, Morales and Schultheis,
https://cs.uwaterloo.ca/journals/JIS/VOL12/Schlicker/schlicker.pdf, §§5–7.
At any fixed interior distance each nearest pair supplies one possible point
on its segment. Equality in the triangle inequality forces this description
and makes the pair unique (crossing pairs would give a shorter distance).
Both Hausdorff bounds hold exactly when every vertex is covered.
Thus a set is encoded by one Boolean per edge. No counts are assumed.
-/

namespace OMA.S_oeis_a152930_c2

/-- The four bits run cyclically around a square. The two connector
edges incident to opposite corners have selection flags l and r. -/
def covered (l r : Bool) (e : Bool × Bool × Bool × Bool) : Bool :=
  (l || e.1 || e.2.2.2) && (e.1 || e.2.1) &&
  (r || e.2.1 || e.2.2.1) && (e.2.2.1 || e.2.2.2)

/-- Last square, with no outgoing edge. -/
def lastSquare (l : Bool) :=
  Finset.univ.filter (fun e => covered l false e = true)

/-- A nonterminal square and the first edge of its two-edge link.
The second edge has flag t. The middle vertex needs either edge. -/
def block (l t : Bool) :=
  Finset.univ.filter (fun p : Bool × Bool × Bool × Bool × Bool =>
    covered l p.1 p.2 = true ∧ (p.1 || t) = true)

/-- Edge covers of n+1 squares with incoming flag l. The disjoint
alternatives record absence or presence of the link's second edge. -/
def Covers : ℕ → Bool → Type
  | 0, l => ↥(lastSquare l)
  | n+1, l => (↥(block l false) × Covers n false) ⊕
               (↥(block l true) × Covers n true)

/-- Offset one, with zero constant coefficient. -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | n+1 => Nat.card (Covers n false)

open PowerSeries

/-- All three recurrence indices must be positive. At degree two
the numerator contributes an extra one. -/
theorem main : (∀ n : ℕ, 3 ≤ n → a n = 25 * a (n-1) - a (n-2)) ∧
    PowerSeries.mk a * (1 - 25 * X + X ^ 2) = X * (7 + X) := by sorry

end OMA.S_oeis_a152930_c2
