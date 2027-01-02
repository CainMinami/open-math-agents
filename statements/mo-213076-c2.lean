-- corrects: mo-213076
import Mathlib

/-!
MathOverflow 213076. A single-binomial formula for the requested coefficient
of G, with a normalized Krawtchouk factor. The factor takes only a linear
number of arithmetic operations by keeping two successive values. This is
a recurrence formula, with no claim that the answer is a bare binomial.
-/
namespace OMA.S_mo_213076_c2
open Polynomial Complex

noncomputable def weight (n k : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (z * k + ↑(n - k)) / n
  | j + 2 =>
    ((z * k + ↑(n - k) - (1 + z) * (j + 1)) * weight n k z (j + 1)
      + z * (j + 1) * weight n k z j) / (n - (j + 1) : ℂ)

theorem main : ∀ n k l : ℕ, k ≤ n → l ≤ k →
    (C (1 / 2 : ℂ) * ((1 + C I * X)^k + (1 - C I * X)^k) *
      (1 + X)^(n-k)).coeff l =
    (n.choose l : ℂ) * ((weight n k I l + weight n k (-I) l) / 2) := by sorry

end OMA.S_mo_213076_c2
