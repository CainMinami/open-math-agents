-- corrects: mo-87037
import Mathlib

/-!
# 素数阶循环群中的扩张平移序列

原题 https://mathoverflow.net/questions/87037 询问当 0 < |A| ≤ p/2 时，
能否保证至少 p log |A| / |A| 个平移依次引入新元素。
这里 log 为自然对数，下界按实数比较，不向下取整。
-/

namespace OMA.S_mo_87037_c2

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty → 2 * A.card ≤ p →
      ∃ (k : ℕ) (a : ℕ → ZMod p),
        (p : ℝ) * Real.log (A.card : ℝ) / (A.card : ℝ) ≤ (k : ℝ) ∧
        ∀ i < k, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j) := by sorry

end OMA.S_mo_87037_c2
