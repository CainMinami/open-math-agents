-- corrects: mo-369735
import Mathlib

namespace OMA.S_mo_369735_c2

/-!
After subtracting successive differences (i+1)^k - i^k, the count is a
and the remainder is r = n - a^k. Refine the fractional part by secants
with fixed upper endpoint a+1. The polynomial denominator avoids 0/0.
-/

noncomputable def powerSlope (k : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)

noncomputable def refine (k a r : ℕ) (x : ℝ) : ℝ :=
  x + (r - (((a : ℝ) + x) ^ k - (a : ℝ) ^ k)) / powerSlope k (a + 1) (a + x)

noncomputable def fraction (k a r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => refine k a r (fraction k a r i)

theorem main : ∀ n k : ℕ, 2 ≤ k →
    ∃ a : ℕ, a ^ k ≤ n ∧ n < (a + 1) ^ k ∧
      let r := n - a ^ k
      let x := fraction k a r
      x 1 = (r : ℝ) / (((a : ℝ) + 1) ^ k - (a : ℝ) ^ k) ∧
      Monotone x ∧
      ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ ((a : ℝ) + y) ^ k = n ∧
        Filter.Tendsto x Filter.atTop (nhds y) := by sorry

end OMA.S_mo_369735_c2
