-- corrects: mo-421014
import Mathlib

/-!
MathOverflow 421014. For every positive odd k, including weight two (k = 1),
rescaling the normalized Eisenstein series to have positive Fourier coefficients
σ_k gives constant term ζ(-k)/2. Thus including index zero makes convolution
of the extended divisor sums exactly the coefficient rule for products.
-/
namespace OMA.S_mo_421014_c2

open Complex UpperHalfPlane EisensteinSeries ModularForm
open scoped Real ArithmeticFunction.sigma

theorem main : ∀ k : ℕ, Odd k → ∀ z : ℍ,
    riemannZeta (-(k : ℂ)) / 2 *
      (if h : 3 ≤ k + 1 then E h z else E2 z) =
    riemannZeta (-(k : ℂ)) / 2 +
      ∑' n : ℕ+, (σ k n : ℂ) * exp (2 * π * Complex.I * z) ^ (n : ℕ) := by sorry

end OMA.S_mo_421014_c2
