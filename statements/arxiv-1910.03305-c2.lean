-- corrects: arxiv-1910.03305
import Mathlib

/-!
# Sphere fitting: when every configuration of m points lies on a sphere

Source: https://arxiv.org/abs/1910.03305
Credit: @pankajarm; the sphere-fitting problem and the hypothesis variety are due to
Oliver Gäfvert (Computational complexity of learning algebraic varieties).

A configuration of `m` points `x₁, …, xₘ` in `ℂⁿ` fits a (generalized) sphere when some nonzero
coefficient vector `(a, b, c)` satisfies `a Σⱼ xᵢⱼ² + Σⱼ bⱼ xᵢⱼ + c = 0` for every `i`; the fitting
configurations form the hypothesis variety of the source. This is a partial answer: for `n ≥ 1`
it proves that every configuration fits if and only if `m ≤ n + 1`. So for `m ≤ n + 1` the
hypothesis variety is all of `ℂ^{mn}` (so its ED degree is trivially 1, a consequence not
formalized here), while for `m ≥ n + 2` it is a proper subset. The closed formula for the ED
degree when `m ≥ n + 2` is not covered.
-/

namespace OMA.S_arxiv_1910_03305_c2

/-- The points `x i` all lie on the quadric `a Σ xⱼ² + Σ bⱼ xⱼ + c = 0` for a nonzero
coefficient vector. -/
def FitsSphere {m n : ℕ} (x : Fin m → Fin n → ℂ) : Prop :=
  ∃ (a : ℂ) (b : Fin n → ℂ) (c : ℂ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ∀ i, a * ∑ j, x i j ^ 2 + ∑ j, b j * x i j + c = 0

theorem main : ∀ m n : ℕ, 1 ≤ n → ((∀ x : Fin m → Fin n → ℂ, FitsSphere x) ↔ m ≤ n + 1) := by
  sorry

end OMA.S_arxiv_1910_03305_c2
