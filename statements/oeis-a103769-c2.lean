-- corrects: oeis-a103769
import Mathlib

/-!
A103769, https://oeis.org/A103769 (Paul Barry), offset 0.
The coefficients of (1 + X + X²)^n form row n of A027907.
We characterize exactly which constant multiplier of the leading term
makes R. J. Mathar's conjectured recurrence valid, including the printed
choice 1 and the correction 4.
-/
namespace OMA.S_oeis_a103769_c2
open Polynomial

noncomputable def a (n : ℕ) : ℤ :=
  ((1 + X + X^2 : ℤ[X])^n).sum fun k c => c * (k.choose (k / 2) : ℤ)

theorem main : ∀ d : ℤ, (∀ n : ℕ, 4 ≤ n →
    d * n * (2 * (n : ℤ) + 1) * a n + 2 * (-61 * (n : ℤ) ^ 2 + 57 * n - 20) * a (n - 1)
      + 3 * (205 * (n : ℤ) ^ 2 - 523 * n + 346) * a (n - 2)
      - 72 * ((n : ℤ) - 2) * (16 * n - 33) * a (n - 3)
      + 567 * ((n : ℤ) - 2) * ((n : ℤ) - 3) * a (n - 4) = 0) ↔ d = 4 := by sorry

end OMA.S_oeis_a103769_c2
