-- corrects: mo-434721
import Mathlib

/-!
# Batch pruning of exponent cases
MathOverflow 434721, https://mathoverflow.net/questions/434721

Work at a fixed Hamming weight d. A point is a strictly decreasing tuple of
natural exponents. As in the question, only lattice coverage matters.
Group the input in a binary tree, preferably balanced. Try deleting a whole
block against everything still live outside it. Split only on failure.
For half-space input with integer coefficients each test asks whether a
quantifier-free linear integer formula is unsatisfiable: require ordered
exponents, some inside case, and the negation of every outside case.

The bound counts calls to this decision procedure, not solver time or the
cost of constructing queries. The result is inclusion-minimal among the
original cases, with no claim of minimum cardinality or convex merging.
-/

namespace OMA.S_mo_434721_c2

structure Region (d : ℕ) where
  carrier : Set (Fin d → ℝ)
  convex : Convex ℝ carrier

def points {d : ℕ} (C : ℕ → Region d) (s : Finset ℕ) : Set (Fin d → ℕ) :=
  {x | StrictAnti x ∧ ∃ i ∈ s, (fun k => (x k : ℝ)) ∈ (C i).carrier}

inductive Block where
  | leaf (i : ℕ)
  | fork (l r : Block)

def Block.ids : Block → Finset ℕ
  | .leaf i => {i}
  | .fork l r => l.ids ∪ r.ids

def Block.height : Block → ℕ
  | .leaf _ => 0
  | .fork l r => max l.height r.height + 1

abbrev Test := Finset ℕ → Finset ℕ → Bool

/-- Return surviving indices and the number of coverage tests. -/
def prune (test : Test) : Block → Finset ℕ → Finset ℕ × ℕ
  | .leaf i, outside =>
    if test {i} outside then (∅, 1) else ({i}, 1)
  | .fork l r, outside =>
    if test (l.ids ∪ r.ids) outside then (∅, 1)
    else
      let a := prune test l (r.ids ∪ outside)
      let b := prune test r (a.1 ∪ outside)
      (a.1 ∪ b.1, 1 + a.2 + b.2)

theorem main :
    ∀ (d : ℕ) (C : ℕ → Region d) (test : Test),
    (∀ s t, test s t = true ↔ points C s ⊆ points C t) →
    ∀ tree : Block, let result := prune test tree ∅
    result.1 ⊆ tree.ids ∧
    points C result.1 = points C tree.ids ∧
    (∀ i ∈ result.1, ∃ x ∈ points C {i}, x ∉ points C (result.1.erase i)) ∧
    result.2 ≤ 1 + 2 * tree.height * result.1.card := by sorry

end OMA.S_mo_434721_c2
