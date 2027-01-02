-- corrects: mo-490781
import Mathlib

/-!
Minimum number of k-element nonnegative-sum subsets of a zero-sum set (MMS conjecture),
https://mathoverflow.net/questions/490781
Credit: @pankajarm
`A n k` is the least number of `k`-subsets of `Fin n` with nonnegative sum, over `x : Fin n → ℝ`
with `∑ x ≥ 0`. For `1 ≤ k ≤ n`, `main` proves the two upper bounds behind the conjectured formulas:
`A n k ≤ C(n-1, k-1)` (one entry `n-1`, the rest `-1`) and, when `k ∤ n`, `A n k ≤ C(n - ⌊n/k⌋, k)`
(`n - ⌊n/k⌋` entries `⌊n/k⌋`, the rest `-(n - ⌊n/k⌋)`), the standard extremal examples of
Manickam–Miklós. Partial answer: the matching lower bounds (the MMS and MM conjectures) are not covered.
-/

namespace OMA.S_mo_490781_c2

/-- The number of `k`-subsets of `Fin n` with nonnegative `x`-sum. -/
noncomputable def cnt (n k : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ 0 ≤ ∑ i ∈ S, x i)).card

/-- `A(n, k)`. -/
noncomputable def A (n k : ℕ) : ℕ := sInf {m | ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ m = cnt n k x}

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    A n k ≤ (n - 1).choose (k - 1) ∧
    (¬ k ∣ n → A n k ≤ (n - n / k).choose k) := by sorry

end OMA.S_mo_490781_c2
