-- corrects: oeis-a034171-c2
import Mathlib

/-!
# OEIS A034171: Exact Characterization of the Mod-p^2 Congruence

Source: https://oeis.org/A034171

## Mathematical background
With offset `0`, OEIS A034171 is defined by
`entry n = 3^n * (3*n + 1)!!! / (n + 1)!`, where `(3*n + 1)!!! = ∏ k ∈ Finset.range (n + 1), (3*k + 1)`
and the division is exact in `ℕ`. Reindexing with offset `1` gives `a n = entry (n - 1)` for `n ≥ 1`.

The OEIS entry conjectures that for every prime `p ≡ 1 (mod 3)`,
`a (p * n) ≡ a n (mod p^2)` holds for all positive integers `n` except those of the form
`n = m * p + k` with `0 ≤ m ≤ (p - 1) / 3` and `1 ≤ k ≤ (p - 1) / 3`.

## What this edition corrects over `oeis-a034171-c2`
The original literal statement `oeis-a034171` fails at `p = 7, n = 50 = 1 * 7^2 + 0 * 7 + 1`.
The previous edition `oeis-a034171-c2` replaced `n = m * p + k` by the congruence
`n ≡ m * p + k [MOD p ^ 2]` and stated only the one-way implication
`¬ excluded p n → a (p * n) ≡ a n [MOD p ^ 2]`. That condition is strictly weaker than the true
answer for three mathematical reasons:
1. It gives only a sufficient condition and does not prove that the congruence fails on exceptions.
2. The true exception set is not periodic modulo `p ^ 2`: it only agrees with the modulo-`p ^ 2`
   pattern for `n < ((p - 1) / 3 + 1) * p ^ 2` (for `p = 7`, up to `n = 147`). Whenever any base-`p`
   digit of `n` exceeds `(p - 1) / 3` (first at `p = 7, n = 148 = 3 * 7^2 + 1`, where `148 ≡ 1 (mod 49)`),
   we have `p ∣ a n` and `a (p * n) ≡ a n [MOD p ^ 2]` still holds.
3. When `3 ^ (p - 1) ≡ 1 [MOD p ^ 2]` (for instance at `p = 1006003`, which is prime and `≡ 1 (mod 3)`),
   the congruence `a (p * n) ≡ a n [MOD p ^ 2]` holds for every positive integer `n` without exception.

This edition (`oeis-a034171-c3`) gives the complete if-and-only-if characterization for all primes
`p ≡ 1 (mod 3)` and all positive integers `n`: `a (p * n) ≡ a n [MOD p ^ 2]` holds if and only if
`3 ^ (p - 1) ≡ 1 [MOD p ^ 2]`, or `p ∣ n`, or at least one base-`p` digit of `n` exceeds `(p - 1) / 3`.

The definitions `entry` and `a` are reused from `oeis-a034171-c2`.
-/

namespace OMA.S_oeis_a034171_c3

/-- The OEIS A034171 sequence with offset `0`: `3^n * (3*n + 1)!!! / (n + 1)!`. -/
def entry (n : ℕ) : ℕ :=
  (3 ^ n * ∏ k ∈ Finset.range (n + 1), (3 * k + 1)) / Nat.factorial (n + 1)

/-- The sequence reindexed with offset `1`. -/
def a (n : ℕ) : ℕ :=
  entry (n - 1)

/-- Exact characterization of when `a (p * n) ≡ a n [MOD p ^ 2]` holds for primes `p ≡ 1 (mod 3)`
and positive integers `n`. -/
theorem main :
    ∀ p n : ℕ, p.Prime → p ≡ 1 [MOD 3] → 0 < n →
      (a (p * n) ≡ a n [MOD p ^ 2] ↔
        3 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∨ p ∣ n ∨
          ∃ d ∈ Nat.digits p n, (p - 1) / 3 < d) := by
  sorry

end OMA.S_oeis_a034171_c3
