-- corrects: oeis-a131626
import Mathlib

/-!
# OEIS A131626 的初等统一上界

来源 https://oeis.org/A131626 （OEIS Foundation，CC BY-SA 4.0）。
Cino Hilliard 提出的逐行有限性由模 3 分类直接得到，并非未解决问题。
按社区评审给出的上界，每行至多有八个连续的起始素数。
-/

namespace OMA.S_oeis_a131626_c2

/-- 第 x 行的导数值，索引 i 对应原条目中的 p = i + 1。 -/
noncomputable def entry (x i : ℕ) : ℕ :=
  2 * Nat.nth Nat.Prime i * x + Nat.nth Nat.Prime (i + 1)

/-- 每个正整数 x 的行恰有 k 个起始素数，第 k + 1 项为非素数。 -/
theorem main :
    ∀ x : ℕ, 0 < x → ∃ k : ℕ, k ≤ 8 ∧
      (∀ i < k, Nat.Prime (entry x i)) ∧ ¬ Nat.Prime (entry x k) := by sorry

end OMA.S_oeis_a131626_c2
