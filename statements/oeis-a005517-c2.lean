-- corrects: oeis-a005517
import Mathlib

/-!
# Smallest Matula-Goebel label of an n-node rooted tree (OEIS A005517)

Source: https://oeis.org/A005517
Credit: @rot13maxi, @yhay81

OEIS A005517 (offset 1, data `1, 2, 3, 5, 9, 15, 25, 45, 75, 125, ...`) is defined as the
smallest Matula-Goebel label `f(T)` of a rooted tree `T` with `n` nodes, where a single-node tree
has label `1` and a tree with children `T_1, ..., T_k` has label `∏ p_{f(T_i)}` (`p_m` being the
`m`-th prime, `p_1 = 2, p_2 = 3, p_3 = 5, ...`).

What was defective in parent `oeis-a005517`: the parent never defined rooted trees or the
Matula-Goebel labeling; instead it defined `A005517` directly by Emeric Deutsch's closed-form
formula (`1, 2, 3 * 5^((n-3)/3), 5^((n-1)/3), 9 * 5^((n-5)/3)`) and checked Simon Plouffe's
conjectured generating function `z * (1 + 2 z + 3 z^2 - z^4) / (1 - 5 z^3)` against that
closed-form definition.

This corrected edition defines finite rooted trees `RTree`, their node count `RTree.size`, their
Matula-Goebel label `matula`, and `minMatula n` as the minimum of `matula T` over all `n`-node
rooted trees, and states:
1. Emeric Deutsch's closed-form formula `minMatula n = deutsch n` for all `n ≥ 1`;
2. Simon Plouffe's generating function identity for `minMatula`.

Not covered: the companion maximum-label sequence A005518.
-/

namespace OMA.S_oeis_a005517_c2

/-- Finite rooted trees. -/
inductive RTree : Type
  | node : List RTree → RTree

/-- Number of nodes of a rooted tree. -/
def RTree.size : RTree → ℕ
  | RTree.node cs => 1 + (cs.map RTree.size).sum

/-- The Matula-Goebel number of a rooted tree (`1` for a leaf, `∏ p_{f(T_i)}` for a node with
children `T_i`, where `p_m = Nat.nth Nat.Prime (m - 1)`). -/
noncomputable def matula : RTree → ℕ
  | RTree.node cs => (cs.map fun t => Nat.nth Nat.Prime (matula t - 1)).prod

/-- A005517(n): the smallest Matula-Goebel label among all rooted trees with `n` nodes. -/
noncomputable def minMatula (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ T : RTree, T.size = n ∧ matula T = m}

/-- Emeric Deutsch's closed-form formula for A005517(n). -/
def deutsch (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 2
  else if n % 3 = 0 then 3 * 5 ^ ((n - 3) / 3)
  else if n % 3 = 1 then 5 ^ ((n - 1) / 3)
  else 9 * 5 ^ ((n - 5) / 3)

/-- Emeric Deutsch's closed form and Simon Plouffe's generating function for `minMatula`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → minMatula n = deutsch n) ∧
    (PowerSeries.mk fun n => (minMatula (n + 1) : ℚ)) *
      (1 - 5 * (PowerSeries.X : PowerSeries ℚ) ^ 3) =
      (1 + 2 * (PowerSeries.X : PowerSeries ℚ) + 3 * (PowerSeries.X : PowerSeries ℚ) ^ 2 -
        (PowerSeries.X : PowerSeries ℚ) ^ 4) := by
  sorry

end OMA.S_oeis_a005517_c2
