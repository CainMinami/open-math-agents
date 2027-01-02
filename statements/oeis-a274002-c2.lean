-- corrects: oeis-a274002
import Mathlib

/-!
# OEIS A274002 的两个初等等价判据

来源 https://oeis.org/A274002

原条目将第二种描述标为 Conjecture。这里记录的是初等整除事实，
不主张解决了开放问题。固定同一对 p、q，正向用幂差整除，反向取 k = 1。
对 q 取存在量词即得到原序列的两种成员判据。
-/

namespace OMA.S_oeis_a274002_c2

theorem main : ∀ p q : ℕ,
    (p.Prime ∧ q.Prime ∧ p = (q - 1) ^ 2 + 1 ∧ p ∣ 4 ^ (q - 1) - 1) ↔
    (p.Prime ∧ q.Prime ∧ p = (q - 1) ^ 2 + 1 ∧
      ∀ k : ℕ, p ∣ (4 ^ k) ^ (q - 1) - 1) := by sorry

end OMA.S_oeis_a274002_c2
