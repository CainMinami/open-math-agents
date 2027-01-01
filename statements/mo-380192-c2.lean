-- corrects: mo-380192
import Mathlib

/-!
For an algebraic number in any number field K, take any positive denominator b
and any R ≥ 1 bounding its conjugates. The primitive minimal polynomial is
characterized up to sign as a nonzero generator of the integral vanishing ideal.
Bounding all coefficients bounds its naive height. The factorial occurs just
once before raising to the field degree, giving log height O_K,α(k log k).
Source https://mathoverflow.net/questions/380192
-/
namespace OMA.S_mo_380192_c2
open Polynomial
theorem main : ∀ (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (a : K) (b : ℕ), 0 < b → IsIntegral ℤ ((b : K) * a) →
    ∀ R : ℝ, 1 ≤ R → (∀ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ ≤ R) →
    ∀ (k : ℕ) (p : ℤ[X]), p ≠ 0 →
    (∀ q : ℤ[X], p ∣ q ↔ aeval (∑ j ∈ Finset.range (k+1), a^j / (j.factorial : K)) q = 0) →
    ∀ i : ℕ, ‖(p.coeff i : ℂ)‖ ≤
      (2 * ((k.factorial * b^k : ℕ) : ℝ) * ((k : ℝ) + 1) * R^k) ^ Module.finrank ℚ K := by sorry
end OMA.S_mo_380192_c2
