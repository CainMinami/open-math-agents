-- corrects: oeis-a123167
import Mathlib

/-!
OEIS A123167, https://oeis.org/A123167
Wesley Ivan Hurt 的分子猜想。直接从常数的简单连分数提取部分商，
并同时验证展开永不终止。第一个部分商的下标为 1。
-/
namespace OMA.S_oeis_a123167_c2

noncomputable def c : ℝ :=
  Real.sqrt 2 * (Real.exp (Real.sqrt 2) + 1) / (Real.exp (Real.sqrt 2) - 1)

noncomputable def tail : ℕ → ℝ
  | 0 => c
  | k + 1 => (tail k - ⌊tail k⌋)⁻¹

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (⌊tail (n - 1)⌋ : ℤ) = (4 / n - 2 / n ^ 2 : ℚ).num ∧
      (⌊tail (n - 1)⌋ : ℝ) < tail (n - 1) := by sorry

end OMA.S_oeis_a123167_c2
