-- corrects: oeis-a074760
import Mathlib

/-!
# A074760 : Decimal expansion of lambda(1) in Li's criterion

Source: https://oeis.org/A074760
Credit: @pankajarm

## The entry
Name: `Decimal expansion of lambda(1) in Li's criterion.` Offset 0, data 0, 2, 3, 0, 9, 5, 7, 0, 8, 9, ...
Formula: `-B = Gamma/2 + 1 - log(4*Pi)/2 = 0.0230957...`, where Gamma is Euler's constant.
Comment: `Decimal expansion of -B = (1/2)*Sum_{r in Z} 1/r/(1-r) where Z is the set of zeros of the Riemann zeta function
which lie in the strip 0 <= Re(z) <= 1.`

## What is stated
This is BACKGROUND: the entry's closed formula for lambda(1), proved from the definition of Li's coefficients. The theorem says:
* the function `xi` used here is entire, and it equals `s(s-1)/2 * pi^(-s/2) * Gamma(s/2) * zeta(s)` for every complex `s`
  other than 1, 0, -2, -4, ..., so it is the usual Riemann xi function (at the excluded points a factor of the product
  has a pole, and the values of `xi` are fixed by continuity);
* `lambda 1 = Gamma/2 + 1 - log(4*Pi)/2`, where `lambda n` is Li's coefficient, that is, the n-th derivative of
  `s^(n-1) * log (xi s)` at `s = 1`, divided by `(n-1)!`;
* this number lies strictly between 0.02 and 0.03, so that its first two decimal digits are 0, 2 as in the entry.
Conventions: `log` is the principal branch. It is analytic near `xi 1 = 1/2`. The factor 1/2 in `xi` does not influence `lambda 1`.
Not covered: the digits after the second one; the expression as a sum over the zeros of zeta; whether the number is
rational, which the entry reports as unknown; Li's criterion itself.

## How it is settled
With Riemann's completed zeta function written as `L(s) - 1/s - 1/(1-s)`, `L` entire, one has `2 xi(s) = s(s-1) L(s) + 1`. Hence
`lambda 1 = xi'(1)/xi(1) = L(1)`, and Mathlib contains the value `L(1) = (Gamma - log(4*Pi))/2 + 1`, which is the hard part.
The numerical bounds come from the harmonic numbers of index 127 and 128 and from bounds for log 2 and Pi.

## Earlier work
The parent statement only said that each number of a typed-in list of 100 digits is less than 10; lambda(1) did not occur in it.
Tachy reported this in review issue 172124; CydeWeys, RicoMinovo, jswiergo and scott-cmd11 confirmed it. The formula is classical
(see Edwards, Riemann's Zeta Function, cited in the entry).
-/

namespace OMA.S_oeis_a074760_c2

/-- The Riemann xi function, written with Mathlib's entire function `completedRiemannZeta₀`. -/
noncomputable def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- Li's coefficient: the n-th derivative of `s^(n-1) log (xi s)` at 1, divided by `(n-1)!` (for `n >= 1`). -/
noncomputable def lambda (n : ℕ) : ℂ :=
  iteratedDeriv n (fun s : ℂ => s ^ (n - 1) * Complex.log (xi s)) 1 / ((n - 1).factorial : ℂ)

theorem main :
    Differentiable ℂ xi ∧
    (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -2 * (n : ℂ)) →
      xi s = s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s) ∧
    lambda 1 = ((Real.eulerMascheroniConstant / 2 + 1 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ) ∧
    (0.02 : ℝ) < Real.eulerMascheroniConstant / 2 + 1 - Real.log (4 * Real.pi) / 2 ∧
    Real.eulerMascheroniConstant / 2 + 1 - Real.log (4 * Real.pi) / 2 < (0.03 : ℝ) := by
  sorry

end OMA.S_oeis_a074760_c2
