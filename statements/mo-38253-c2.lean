-- corrects: mo-38253
import Mathlib

/-!
Numerical approximation for https://mathoverflow.net/questions/38253

By Euler's identity each exponential pair equals twice the cosine.
Use c = 2π for the integral as printed, or c = 1 for the normalization
that counts zero signed sums. The midpoint rule uses N product evaluations.
-/
namespace OMA.S_mo_38253_c2

open Real

noncomputable def integrand {n : ℕ} (a : Fin n → ℤ) (c x : ℝ) : ℝ :=
  ∏ k, 2 * cos (c * (a k : ℝ) * x)

theorem main : ∀ (n : ℕ) (a : Fin n → ℤ) (c : ℝ) (N : ℕ), 0 < N →
    |(∫ x in -π..π, integrand a c x) / (2 * π) -
      (∑ j ∈ Finset.range N, integrand a c (-π + ((j : ℝ) + 1/2) * (2 * π / N))) / N|
    ≤ 2 ^ n * (∑ k, |c * (a k : ℝ)|) * (π / N) := by sorry

end OMA.S_mo_38253_c2
