-- corrects: oeis-a126180-c2
import Mathlib

/-!
# A126180: Branches of all hex trees, generating function, and recurrence

Source: https://oeis.org/A126180

OEIS A126180 (offset 1) counts the total number `a(n)` of branches across all hex trees with `n`
edges (`n >= 1`), beginning `3, 11, 48, 224, 1071, 5169, 25053, 121711, 592233, ...`.
A hex tree is a rooted tree in which every vertex has `0`, `1`, or `2` children, and when only one
child is present it is distinguished as left, median, or right. A branch is a maximal downward path
whose internal vertices each have one child; equivalently, the branches are in bijection with edges
leaving the root or a vertex with two children. The entry gives the generating function
`G(z) = (1 - 3z) * (2 - 9z + 5z^2 - (2 - 3z) * sqrt(1 - 6z + 5z^2)) / (2z^2 * sqrt(1 - 6z + 5z^2))`
and the conjectured holonomic recurrence
`-2*(n+2)*(239*n-1252)*a(n) + 21*(220*n^2-997*n-578)*a(n-1)`
`+ (-12902*n^2+76676*n-77157)*a(n-2) + 15*(n-3)*(584*n-2237)*a(n-3) = 0`.

## Changes from `oeis-a126180-c2`

The tree, edge, binary-vertex, branch, and sequence definitions (`HexTree`, `edges`, `binCount`,
`branches`, `a`) are reused from `oeis-a126180-c2`. Two mathematical gaps in `oeis-a126180-c2` are
fixed here:
1. `oeis-a126180-c2` stated the recurrence only for `n >= 4`, omitting the `n = 3` case. At `n = 3`,
   the factor `(n - 3)` in the `a(n - 3)` coefficient vanishes, so only `a(1)`, `a(2)`, and `a(3)`
   enter and the recurrence holds (`256800 - 367059 + 110259 = 0`), while `n = 1` and `n = 2` fail.
   This edition states the recurrence for the full valid range `n >= 3`, written in the factored
   form of the entry.
2. In the generating-function conjunct, `oeis-a126180-c2` included an unused hypothesis on an
   auxiliary series `T` and did not state the existence and uniqueness of the square root `Q` of
   `1 - 6*X + 5*X^2` with constant term `1`. This edition drops the unused hypothesis and states
   existence and uniqueness of `Q` explicitly together with the cleared-denominator generating
   function identity.
-/

namespace OMA.S_oeis_a126180_c3

open PowerSeries

/-- A hex tree: a leaf, a root with one child in one of three positions (left, median, right)
and the subtree of that child, or a root with a left and a right child and their subtrees. -/
inductive HexTree : Type
  | leaf : HexTree
  | one (d : Fin 3) (t : HexTree) : HexTree
  | two (l r : HexTree) : HexTree

namespace HexTree

/-- The number of edges. -/
def edges : HexTree → ℕ
  | leaf => 0
  | one _ t => edges t + 1
  | two l r => edges l + edges r + 2

/-- The number of vertices with two children. -/
def binCount : HexTree → ℕ
  | leaf => 0
  | one _ t => binCount t
  | two l r => binCount l + binCount r + 1

/-- The number of branches: one for each edge leaving the root or a vertex with two children. -/
def branches : HexTree → ℕ
  | leaf => 0
  | one _ t => 1 + 2 * binCount t
  | two l r => 2 + 2 * binCount l + 2 * binCount r

end HexTree

/-- The number of branches in all hex trees with n edges. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : HexTree | t.edges = n}, t.branches

/-- Existence and uniqueness of the formal square root of `1 - 6*X + 5*X^2` with constant term `1`,
the cleared-denominator generating function identity for `a`, and the conjectured holonomic
recurrence for all `n >= 3`. -/
theorem main :
    (∃! Q : ℚ⟦X⟧, Q ^ 2 = 1 - 6 * X + 5 * X ^ 2 ∧ constantCoeff Q = 1) ∧
    (∀ Q : ℚ⟦X⟧, Q ^ 2 = 1 - 6 * X + 5 * X ^ 2 → constantCoeff Q = 1 →
      2 * X ^ 2 * Q * PowerSeries.mk (fun n => (a n : ℚ)) =
        (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q)) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-2 * ((n : ℚ) + 2) * (239 * n - 1252)) * (a n : ℚ)
        + 21 * (220 * (n : ℚ) ^ 2 - 997 * n - 578) * (a (n - 1) : ℚ)
        + (-12902 * (n : ℚ) ^ 2 + 76676 * n - 77157) * (a (n - 2) : ℚ)
        + 15 * ((n : ℚ) - 3) * (584 * n - 2237) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a126180_c3
