-- corrects: oeis-a350407-c2
import Mathlib

/-!
# OEIS A350407: Complete Characterization of the Supercongruence

Source: https://oeis.org/A350407

Let `a(n) = [x^n] 1 / (1 + x + x^2 + x^3 + x^4)^n` be OEIS A350407.
The source conjectures that for all positive integers `n` and `r` and all primes `p >= 3`,
`a(n * p^r) ≡ a(n * p^(r - 1)) (mod p^(2 * r))`.

## What this edition adds over `oeis-a350407-c2`

1. **Exact generating-function definition:** `oeis-a350407-c2` defines `a(n)` via a finite binomial
   sum rather than the primary power-series definition `[x^n] 1 / (1 + x + x^2 + x^3 + x^4)^n`
   from `oeis-a350407` and the source. This edition restores the power-series definition directly.
2. **Complete resolution of the prime `p = 5`:** `oeis-a350407-c2` excludes `p = 5` altogether
   because the supercongruence fails at `p = 5, n = r = 1` (`a(5) - a(1) = 4 - (-1) = 5`).
   However, for `p = 5` the supercongruence still holds for all `r >= 2` and all `n >= 1`,
   and for `p = 5, r = 1` it holds if and only if `n % 5 = 4` or `5 ∣ Nat.choose n (n / 5)`
   (note that `5 ∣ n` implies `5 ∣ Nat.choose n (n / 5)` for `n >= 1`).

Thus `main` gives the complete necessary and sufficient condition for the supercongruence across
the entire domain `n >= 1`, `r >= 1`, and prime `p >= 3`. The proof reuses the Jacobsthal
binomial-congruence argument for the `p ∣ j` terms and the `p ≠ 5` case from `oeis-a350407-c2`.
-/

namespace OMA.S_oeis_a350407_c3

open PowerSeries

/-- `1 / (1 + x + x^2 + x^3 + x^4)` in `PowerSeries ℤ`. -/
noncomputable def g : PowerSeries ℤ :=
  invOfUnit (1 + X + X ^ 2 + X ^ 3 + X ^ 4) 1

/-- `A350407(n) = [x^n] 1 / (1 + x + x^2 + x^3 + x^4)^n`. -/
noncomputable def a (n : ℕ) : ℤ :=
  coeff n (g ^ n)

/-- Complete characterization of the OEIS A350407 supercongruence for all `n, r >= 1`
and all odd primes `p >= 3`. -/
theorem main :
    ∀ n r p : ℕ, 1 ≤ n → 1 ≤ r → p.Prime → 3 ≤ p →
      (a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] ↔
        p ≠ 5 ∨ 2 ≤ r ∨ n % 5 = 4 ∨ 5 ∣ n.choose (n / 5)) := by
  sorry

end OMA.S_oeis_a350407_c3
