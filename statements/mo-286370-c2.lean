-- corrects: mo-286370
import Mathlib

/-!
# 广义网球赛的两条胜率不等式

原题 https://mathoverflow.net/questions/286370 。各分独立，每分获胜概率为 p。
两条不等式均对所有满足条件的局数与分数成立。
-/

namespace OMA.S_mo_286370_c2

/-- 每轮独立地以概率 p 获胜，己方还需 a 胜、对方还需 b 胜时己方先达标的概率。 -/
noncomputable def W (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | a + 1, b + 1 => p * W p a (b + 1) + (1 - p) * W p (a + 1) b

/-- 每局先赢 k 分，整盘先赢 n 局。 -/
noncomputable def P (p : ℝ) (n k : ℕ) : ℝ := W (W p k k) n n

theorem main : ∀ p : ℝ, 1 / 2 < p → p < 1 → ∀ n k : ℕ, 1 < n → 1 < k →
    (P p n k > P p (n * k) 1 ∧ P p (n * k) 1 = P p 1 (n * k)) ∧
    (k < n → P p n k > P p k n) := by sorry

end OMA.S_mo_286370_c2
