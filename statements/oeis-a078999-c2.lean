-- corrects: oeis-a078999
import Mathlib

/-!
# OEIS A078999: Tennis-ball generating function, Irvine's formula, and Mathar's recurrence

Source: https://oeis.org/A078999 (OEIS Foundation, CC BY-SA 4.0)
(N. J. A. Sloane, Jan 19 2003; Merlini, Sprugnoli, and Verri, *The tennis ball problem*,
J. Combin. Theory A 99 (2002), 307-344; R. J. Mathar, Mar 31 2023; Sean A. Irvine, Jul 02 2025.)

Parent issue: The parent statement `statements/oeis-a078999.lean` (PR #42714, flagged 2026-12-15;
`Credit:` header names AI-generated Claude Code `claude-opus-5-5`, submitted by `@jleguina`) defines
`a n` solely by Sean A. Irvine's 2025 derived formula `(A078995 (n + 1) - (5 * n + 6) * A002293 (n + 1)) / 2`,
without stating the `s = 4` tennis-ball generating function
`A(z) = 6 z T'(z)^2 / T(z) + T'(z)` with `T(z) = 1 + z T(z)^4` (Merlini, Sprugnoli, and Verri)
or proving its coefficient equality with `a n`.

What is stated here (in `theorem main`):
1. Parent statement verbatim: Mathar's order-3, degree-4 D-finite recurrence for Irvine's `a n`
   for all `n ≥ 3`.
2. Existence and uniqueness of the formal power series `T : PowerSeries ℚ` satisfying
   `T = 1 + X * T ^ 4`.
3. For every `T : PowerSeries ℚ` satisfying `T = 1 + X * T ^ 4`, letting
   `tennisGF T = 6 * X * (derivative T) ^ 2 * T⁻¹ + derivative T`:
   - `coeff m T = A002293 m = C(4m, m) / (3m + 1)` for all `m : ℕ`;
   - `coeff n (tennisGF T) = a n` for all `n : ℕ` (exact link from Merlini–Sprugnoli–Verri's
     generating function to Irvine's formula);
   - Mathar's 4-term D-finite recurrence holds directly for `n ↦ coeff n (tennisGF T)` for all
     `n ≥ 3`.

Conventions: `T⁻¹` denotes the multiplicative inverse in `PowerSeries ℚ` (well-defined since
`constantCoeff T = 1`).
Not covered: the generating-tree bijection of Merlini–Sprugnoli–Verri or the Fuss–Catalan
polyomino bijection of Mansour–Ramirez (Theorem 3.3).

Credit: @jleguina, @yhay81
-/

namespace OMA.S_oeis_a078999_c2

/-- A078995(m) = Sum_{k=0..m} C(4k, k) C(4(m-k), m-k). -/
def A078995 (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), (4 * k).choose k * (4 * (m - k)).choose (m - k)

/-- A002293(m) = C(4m, m)/(3m+1). -/
def A002293 (m : ℕ) : ℚ := ((4 * m).choose m : ℚ) / (3 * (m : ℚ) + 1)

/-- A078999(n), by Irvine's formula: (A078995(n+1) - (5n+6) A002293(n+1)) / 2. -/
def a (n : ℕ) : ℚ := ((A078995 (n + 1) : ℚ) - (5 * (n : ℚ) + 6) * A002293 (n + 1)) / 2

/-- Functional equation `T(z) = 1 + z * T(z)^4` for the `s = 4` Fuss–Catalan series. -/
def IsQuarticTreeGF (T : PowerSeries ℚ) : Prop :=
  T = 1 + PowerSeries.X * T ^ 4

/-- Merlini–Sprugnoli–Verri generating function `A(z) = 6 z T'(z)^2 / T(z) + T'(z)` for `s = 4`. -/
noncomputable def tennisGF (T : PowerSeries ℚ) : PowerSeries ℚ :=
  6 * PowerSeries.X * PowerSeries.derivative ℚ T ^ 2 * T⁻¹ + PowerSeries.derivative ℚ T

/-- Mathar's 4-term linear recurrence operator evaluated on a sequence `f : ℕ → ℚ` at `n`. -/
def matharLHS (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  -729 * (3 * (n : ℚ) + 2) * (447758283 * (n : ℚ) - 407746117) * (3 * (n : ℚ) + 4) *
      ((n : ℚ) + 1) * f n +
    216 * (182049960672 * (n : ℚ) ^ 4 + 605681769096 * (n : ℚ) ^ 3 -
      358290749358 * (n : ℚ) ^ 2 - 265170598015 * (n : ℚ) - 38328134998) * f (n - 1) +
    1536 * (30350980224 * (n : ℚ) ^ 4 - 947048676672 * (n : ℚ) ^ 3 +
      1377152586736 * (n : ℚ) ^ 2 - 569141632910 * (n : ℚ) + 54868443093) * f (n - 2) -
    131072 * (4 * (n : ℚ) - 5) * (351198196 * (n : ℚ) - 151260957) * (4 * (n : ℚ) - 7) *
      (2 * (n : ℚ) - 3) * f (n - 3)

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      -729 * (3 * (n : ℚ) + 2) * (447758283 * (n : ℚ) - 407746117) * (3 * (n : ℚ) + 4) *
          ((n : ℚ) + 1) * a n +
        216 * (182049960672 * (n : ℚ) ^ 4 + 605681769096 * (n : ℚ) ^ 3 -
          358290749358 * (n : ℚ) ^ 2 - 265170598015 * (n : ℚ) - 38328134998) * a (n - 1) +
        1536 * (30350980224 * (n : ℚ) ^ 4 - 947048676672 * (n : ℚ) ^ 3 +
          1377152586736 * (n : ℚ) ^ 2 - 569141632910 * (n : ℚ) + 54868443093) * a (n - 2) -
        131072 * (4 * (n : ℚ) - 5) * (351198196 * (n : ℚ) - 151260957) * (4 * (n : ℚ) - 7) *
          (2 * (n : ℚ) - 3) * a (n - 3) = 0) ∧
    (∃! T : PowerSeries ℚ, IsQuarticTreeGF T) ∧
    (∀ T : PowerSeries ℚ, IsQuarticTreeGF T →
      (∀ m : ℕ, PowerSeries.coeff m T = A002293 m) ∧
      (∀ n : ℕ, PowerSeries.coeff n (tennisGF T) = a n) ∧
      (∀ n : ℕ, 3 ≤ n → matharLHS (fun k => PowerSeries.coeff k (tennisGF T)) n = 0)) := by
  sorry

end OMA.S_oeis_a078999_c2
