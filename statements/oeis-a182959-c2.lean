-- corrects: oeis-a182959
import Mathlib

/-!
# OEIS A182959: Expansion of o.g.f. 2*(1+x)^2/(1-2*x+sqrt(1-8*x))

Source: https://oeis.org/A182959
Source data: https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A182/A182959.seq
Credit: @Heart-galaxy, @yhay81

The parent statement `oeis-a182959` bypassed the defining ordinary generating function
`2*(1 + x)^2 / (1 - 2*x + sqrt(1 - 8*x))` by defining `a(n)` directly via Peter Bala's closed
form, and weakened R. J. Mathar's recurrence to eventual validity (`∃ N, ∀ n ≥ N`).

This corrected edition takes any formal power series `S, A : PowerSeries ℚ` satisfying the
defining o.g.f. equations `S^2 = 1 - 8*X`, `coeff 0 S = 1`, and
`A * (1 - 2*X + S) = 2 * (1 + X)^2` (offset 0), and states:
1. Peter Bala's explicit formula (May 15 2023): `coeff 0 A = 1`, `coeff 1 A = 5`, and
   `coeff n A = 3 * 2^n * (3*n - 1) / (n * (n + 1)) * binomial(2*n - 2, n - 1)` for all `n ≥ 2`,
2. R. J. Mathar's second-order recurrence (Jan 22 2020) for the exact valid range `n ≥ 4`:
   `(n + 1) * coeff n A + (-7*n + 3) * coeff (n - 1) A + 4 * (-2*n + 5) * coeff (n - 2) A = 0`.

Not covered: the series-reversion relation with A182960, Gladkovskii's continued fraction, and
Kotesovec's asymptotic formula.
-/

namespace OMA.S_oeis_a182959_c2

open PowerSeries

/-- For the formal power series `A` defined by `2*(1 + X)^2 / (1 - 2*X + sqrt(1 - 8*X))`,
the coefficients satisfy Peter Bala's closed form for all `n ≥ 2` and R. J. Mathar's
second-order recurrence for all `n ≥ 4`. -/
theorem main :
    ∀ S A : PowerSeries ℚ,
      S ^ 2 = 1 - 8 * X →
      coeff 0 S = 1 →
      A * (1 - 2 * X + S) = 2 * (1 + X) ^ 2 →
      coeff 0 A = 1 ∧
      coeff 1 A = 5 ∧
      (∀ n : ℕ, 2 ≤ n →
        coeff n A =
          3 * (2 : ℚ) ^ n * (3 * (n : ℚ) - 1) * (Nat.centralBinom (n - 1) : ℚ) /
            ((n : ℚ) * ((n : ℚ) + 1))) ∧
      (∀ n : ℕ, 4 ≤ n →
        ((n : ℚ) + 1) * coeff n A + (-7 * (n : ℚ) + 3) * coeff (n - 1) A +
          4 * (-2 * (n : ℚ) + 5) * coeff (n - 2) A = 0) := by
  sorry

end OMA.S_oeis_a182959_c2
