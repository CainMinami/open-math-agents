-- corrects: oeis-a129995
import Mathlib

/-!
# OEIS A129995: Integrality, Emeric Deutsch generating function, and failure of k! divisibility at k = 14

Source: https://oeis.org/A129995
Credit: @Genbox, @yhay81

Correction over `oeis-a129995`: the parent statement only checked that `4! = 24` divides
`(n + 1)(n^2 + 2)(n^3 + 3)(n^4 + 4)` (a 5-line `ZMod 24` check), omitting both the
ordinary generating function recorded in the FORMULA section (Emeric Deutsch, Aug 26 2007)
and the non-universality of the `k!` integrality property noted in the COMMENT section.

This corrected edition states for `a n = (n + 1)(n^2 + 2)(n^3 + 3)(n^4 + 4) / 4!` (over `ℚ`):
1. `a n` is an integer for every `n : ℕ` (`24 ∣ (n + 1)(n^2 + 2)(n^3 + 3)(n^4 + 4)`);
2. Emeric Deutsch's generating function identity in `PowerSeries ℚ`:
   `(1 - X) ^ 11 * PowerSeries.mk a =
     1 - 6 * X + 165 * X ^ 2 + 2970 * X ^ 3 + 22480 * X ^ 4 + 55969 * X ^ 5 +
     51511 * X ^ 6 + 16490 * X ^ 7 + 1595 * X ^ 8 + 25 * X ^ 9`;
3. the factorial-quotient integrality property `k! ∣ ∏_{j=1}^k (n^j + j)` does not hold
   for all `k`: at `k = 14` and `n = 2`, `14! ∤ ∏_{j=1}^{14} (2^j + j)`.

Not covered: the full classification of all `k ∈ A131685` for which `k! ∣ ∏_{j=1}^k (n^j + j)`
for every `n : ℕ`.
-/

namespace OMA.S_oeis_a129995_c2

open PowerSeries

/-- Product `∏_{j=1}^k (n^j + j)`. -/
def prodTerm (n k : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 k, (n ^ j + j)

/-- OEIS A129995: `a(n) = (n + 1)(n^2 + 2)(n^3 + 3)(n^4 + 4) / 4!`. -/
def a (n : ℕ) : ℚ := (prodTerm n 4 : ℚ) / (Nat.factorial 4 : ℚ)

theorem main :
    (∀ n : ℕ, ∃ z : ℤ, a n = (z : ℚ)) ∧
    ((1 - (X : PowerSeries ℚ)) ^ 11 * PowerSeries.mk a =
      1 - 6 * X + 165 * X ^ 2 + 2970 * X ^ 3 + 22480 * X ^ 4 + 55969 * X ^ 5 +
      51511 * X ^ 6 + 16490 * X ^ 7 + 1595 * X ^ 8 + 25 * X ^ 9) ∧
    ¬ (Nat.factorial 14 ∣ prodTerm 2 14) := by
  sorry

end OMA.S_oeis_a129995_c2
