-- corrects: mo-57962-c2
import Mathlib

/-!
Matrix normalization for constant row and column sums

Source: https://mathoverflow.net/questions/57962

The original question asks, for any strictly positive `m × n` real matrix `M`, for a general
formula or method giving positive row factors `r : Fin m → ℝ` and column factors
`c : Fin n → ℝ` such that the scaled matrix `N i j = r i * c j * M i j` has all row sums
equal to `1 / m` and all column sums equal to `1 / n`, noting that one factor may be fixed
(for example `r 0 = 1`).

The first edition (`mo-57962`) only treated the `2 × 2` case. The second edition
(`mo-57962-c2`) proved non-constructive existence of positive scaling factors for general
`m, n ≥ 1` by maximizing the smallest row sum over the simplex, without giving an explicit
algorithm with convergence or proving uniqueness of the scaling factors and resulting matrix.

This third edition defines the explicit Sinkhorn-Knopp alternating column-and-row scaling
algorithm (`sinkhornRow`, `sinkhornCol`, `sinkhornMatrix`) for all `m, n ≥ 1` with `r 0 = 1`,
and states that for every strictly positive `m × n` matrix `M`, the Sinkhorn-Knopp iterates
converge to positive balancing factors `(r, c)` with `r 0 = 1`, and that every positive
solution `(r', c')` is uniquely determined up to a single positive scalar multiple
`(t * r, t⁻¹ * c)` (so the balanced matrix `N` is unique).
-/

namespace OMA.S_mo_57962_c3

open Finset Filter Topology

noncomputable section

variable {m n : ℕ}

/-- Given row scaling factors `r`, the column scaling factors making each column sum of
`r i * c j * M i j` equal to `1 / n`. -/
def colScale (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (j : Fin n) : ℝ :=
  1 / ((n : ℝ) * ∑ i, r i * M i j)

/-- Given column scaling factors `c`, the row scaling factors making each row sum of
`r i * c j * M i j` equal to `1 / m`. -/
def rowScale (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (i : Fin m) : ℝ :=
  1 / ((m : ℝ) * ∑ j, M i j * c j)

/-- The `k`-th Sinkhorn-Knopp row scaling vector, normalized so that entry `0` equals `1`. -/
def sinkhornRow [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) : ℕ → Fin m → ℝ
  | 0 => fun _ => 1
  | k + 1 =>
    let c := colScale M (sinkhornRow M k)
    let r := rowScale M c
    fun i => r i / r 0

/-- The `k`-th Sinkhorn-Knopp column scaling vector. -/
def sinkhornCol [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Fin n → ℝ :=
  colScale M (sinkhornRow M k)

/-- The `k`-th Sinkhorn-Knopp scaled matrix. -/
def sinkhornMatrix [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => sinkhornRow M k i * sinkhornCol M k j * M i j

/-- Predicate stating that `(r, c)` are strictly positive scaling factors for `M` such that
`N i j = r i * c j * M i j` has all row sums equal to `1 / m` and all column sums equal to
`1 / n`. -/
def IsBalanced (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧
  (∀ j, 0 < c j) ∧
  (∀ i, (∑ j, r i * c j * M i j) = 1 / (m : ℝ)) ∧
  (∀ j, (∑ i, r i * c j * M i j) = 1 / (n : ℝ))

/-- For every strictly positive `m × n` matrix `M` (`m, n ≥ 1`), the Sinkhorn-Knopp algorithm
converges to positive row and column scaling factors `(r, c)` with `r 0 = 1` balancing `M` to
row sums `1 / m` and column sums `1 / n`, and any positive balancing pair `(r', c')` differs
from `(r, c)` by a single positive scalar multiple `(t * r, t⁻¹ * c)`. -/
theorem main :
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, 0 < M i j) →
      ∃ (r : Fin m → ℝ) (c : Fin n → ℝ),
        IsBalanced M r c ∧
        r 0 = 1 ∧
        (∀ i, Tendsto (fun k => sinkhornRow M k i) atTop (𝓝 (r i))) ∧
        (∀ j, Tendsto (fun k => sinkhornCol M k j) atTop (𝓝 (c j))) ∧
        (∀ i j, Tendsto (fun k => sinkhornMatrix M k i j) atTop (𝓝 (r i * c j * M i j))) ∧
        (∀ (r' : Fin m → ℝ) (c' : Fin n → ℝ), IsBalanced M r' c' →
          ∃ t : ℝ, 0 < t ∧ (∀ i, r' i = t * r i) ∧ (∀ j, c' j = t⁻¹ * c j)) := by
  sorry

end

end OMA.S_mo_57962_c3
