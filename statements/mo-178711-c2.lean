-- corrects: mo-178711
import Mathlib

/-!
# Two-value optimizer property for the K = 2 Vandermonde objective

Source: https://mathoverflow.net/questions/178711
Credit: @jaredwilder, @yhay81

The parent statement quantified over `1 <= K <= N`, allowing a trivial disproof at `K = 1`
where the Vandermonde objective is constant and independent of the variables.
This corrected edition states the exact `K = 2` case of the optimizer property for all `N >= 2`,
where the Vandermonde objective `sum_{i < j} (x_j - x_i)^2` equals `(1/2) * sum_i sum_j (x_i - x_j)^2`:

1. For every `N >= 2` and every `x : Fin N -> R` in `[0, 1]^N`,
   `sum_i sum_j (x i - x j)^2 <= 2 * (N / 2) * (N - N / 2)`.
2. There exists a monotone configuration `x : Fin N -> R` in `[0, 1]^N` attaining this maximum.
3. Every configuration `x` in `[0, 1]^N` attaining this maximum takes only the two boundary
   values `{0, 1}`, and attains both `0` and `1` (so its image has cardinality exactly `2`).

Not covered: the general `K >= 3` Vandermonde objective.
-/

namespace OMA.S_mo_178711_c2

/-- Twice the `K = 2` Vandermonde objective `sum_{i < j} (x_j - x_i)^2`. -/
def obj {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2

/-- The optimal value `2 * floor(N / 2) * ceil(N / 2)`. -/
def optVal (N : ℕ) : ℝ :=
  2 * ((N / 2 : ℕ) : ℝ) * ((N - N / 2 : ℕ) : ℝ)

theorem main :
    ∀ N : ℕ, 2 ≤ N →
      (∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → obj x ≤ optVal N) ∧
      (∃ x : Fin N → ℝ, Monotone x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ obj x = optVal N) ∧
      (∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → obj x = optVal N →
        (∀ i, x i = 0 ∨ x i = 1) ∧ (∃ i, x i = 0) ∧ (∃ j, x j = 1)) := by
  sorry

end OMA.S_mo_178711_c2
