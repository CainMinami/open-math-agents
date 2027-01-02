-- corrects: wp-thomson-problem
import Mathlib

/-!
Thomson problem, https://en.wikipedia.org/wiki/Thomson_problem

The problem itself stays open; this is a partial answer: a lower bound for the minimum energy for every N.
Question: for each N ≥ 2, find the minimum of the Coulomb energy E(x) = ∑_{i<j} 1/|x_i - x_j| of N distinct
points x_1, ..., x_N on the unit sphere of ℝ³.
`main` proves: for every N and every such configuration, E(x) ≥ M √M / N with M = N(N-1)/2 the number of pairs.
The argument is the classical one: ∑_{i<j} |x_i - x_j|² = N² - |∑ x_i|² ≤ N², then Cauchy–Schwarz twice.
This bound equals the known minima 1/2, √3 and 3√6/2 for N = 2, 3, 4 (these equalities are not proved here);
it is below the known minima for N ≥ 5. The exact minimum for general N is not covered.
Configurations and energy are those of the parent statement by @CydeWeys, which stated only N = 2, 3, 4.
Credit: @pankajarm
-/

namespace OMA.S_wp_thomson_problem_c2

/-- `x` is a configuration of `N` distinct points on the unit sphere of `ℝ³`. -/
def IsConfig {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

/-- The Coulomb energy `∑_{i<j} 1 / ‖xᵢ - xⱼ‖` of a configuration. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

theorem main : ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)), IsConfig x →
    ((N : ℝ) * (N - 1) / 2) * Real.sqrt ((N : ℝ) * (N - 1) / 2) / N ≤ energy x := by sorry

end OMA.S_wp_thomson_problem_c2
