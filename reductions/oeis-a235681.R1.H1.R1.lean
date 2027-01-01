import OMAReductions.R_oeis_a235681_R1
import Mathlib

/-!
# A235681. Separate the two ranges of proper divisors

Source: https://oeis.org/A235681 (Zhi-Wei Sun).
Credit: @ckpxgfnksd-max. Statement by @chmillera-hub and correlation
bound by @TheBeems in https://github.com/lefttosolve2/open-math-agents/pull/425788.

Split the prime-power divisors of B at its square root, after removing
B itself. Compare each range to half the logarithm of B. The deficit in
the lower range minus the excess in the upper range is exactly the last
Mangoldt weight. The estimates below are doubled to avoid fractions.
Their common allowance X cancels in the difference.
-/

namespace OMA.R_oeis_a235681_R1_H1_R1

open ArithmeticFunction Finset

private lemma split_terminal (m : ℕ) (w : ℝ) :
    w * (Real.log m - 2 * ∑ d ∈ m.divisors.erase m with d^2 ≤ m, vonMangoldt d) -
      w * ((2 * ∑ d ∈ m.divisors.erase m with ¬ d^2 ≤ m, vonMangoldt d) - Real.log m) =
    2 * (w * vonMangoldt m) := by
  have total : (∑ d ∈ m.divisors.erase m, vonMangoldt d) + vonMangoldt m =
      Real.log m := by
    by_cases h : m = 0
    · simp [h]
    rw [sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl m, h⟩), vonMangoldt_sum]
  rw [← sum_filter_add_sum_filter_not (m.divisors.erase m) (fun d => d^2 ≤ m)
    (fun d => vonMangoldt d)] at total
  rw [← total]
  ring

/-- On arbitrarily late blocks, small prime powers leave a deficit. -/
def H1 : Prop :=
  let A := fun n : ℕ => Nat.nth Nat.Prime (n-1) - n + 1
  let B := fun n : ℕ => n*(n+1) - Nat.nth Nat.Prime (n-1)
  let W := fun n => vonMangoldt n * vonMangoldt (A n)
  ∀ T : ℕ, ∃ X ≥ T, (X : ℝ) + 2 * ((X : ℝ) / Real.log X) <
    (∑ n ∈ Icc X (2*X), W n * (Real.log (B n) -
      2 * ∑ d ∈ (B n).divisors.erase (B n) with d^2 ≤ B n, vonMangoldt d))

/-- Eventually the excess from large proper prime powers is at most X
after doubling. Their complementary divisors lie below the square root. -/
def H2 : Prop :=
  let A := fun n : ℕ => Nat.nth Nat.Prime (n-1) - n + 1
  let B := fun n : ℕ => n*(n+1) - Nat.nth Nat.Prime (n-1)
  let W := fun n => vonMangoldt n * vonMangoldt (A n)
  ∃ T : ℕ, ∀ X ≥ T,
    (∑ n ∈ Icc X (2*X), W n * ((2 *
      ∑ d ∈ (B n).divisors.erase (B n) with ¬ d^2 ≤ B n, vonMangoldt d) - Real.log (B n))) ≤ (X : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a235681_R1.H1 := by
  intro small large T
  let A := fun n : ℕ => Nat.nth Nat.Prime (n-1) - n + 1
  let B := fun n : ℕ => n*(n+1) - Nat.nth Nat.Prime (n-1)
  let W := fun n => vonMangoldt n * vonMangoldt (A n)
  obtain ⟨Y, hy⟩ := large
  obtain ⟨X, hx, lower⟩ := small (max T Y)
  refine ⟨X, (le_max_left _ _).trans hx, ?_⟩
  have upper := hy X ((le_max_right _ _).trans hx)
  change (X : ℝ) + 2 * ((X : ℝ) / Real.log X) <
    (∑ n ∈ Icc X (2*X), W n * (Real.log (B n) -
      2 * ∑ d ∈ (B n).divisors.erase (B n) with d^2 ≤ B n, vonMangoldt d)) at lower
  change
    (∑ n ∈ Icc X (2*X), W n * ((2 *
      ∑ d ∈ (B n).divisors.erase (B n) with ¬ d^2 ≤ B n, vonMangoldt d) - Real.log (B n))) ≤ (X : ℝ) at upper
  have transfer :
    (∑ n ∈ Icc X (2*X), W n * (Real.log (B n) -
      2 * ∑ d ∈ (B n).divisors.erase (B n) with d^2 ≤ B n, vonMangoldt d)) -
    (∑ n ∈ Icc X (2*X), W n * ((2 *
      ∑ d ∈ (B n).divisors.erase (B n) with ¬ d^2 ≤ B n, vonMangoldt d) - Real.log (B n))) =
    2 * ∑ n ∈ Icc X (2*X), W n * vonMangoldt (B n) := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl (fun n _ => split_terminal (B n) (W n))
  change (X : ℝ) / Real.log X < ∑ n ∈ Icc X (2*X), W n * vonMangoldt (B n)
  linarith only [lower, upper, transfer]

end OMA.R_oeis_a235681_R1_H1_R1
