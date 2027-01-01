-- corrects: mo-261217
import Mathlib

/-!
# 超几何函数的乘积与 Bailey 公式

MathOverflow 261217 的回答处理的是 m + n = 2α + 2 的情形。
按 Bailey 的乘积公式 (6.1)，₄F₃ 的最后一个下参数应为 n = 2α + 2 − m。
此处保留原题的正半整数参数和原形式化的实区间，涵盖满足和式的所有正整数 m、n。
一般 m、n 无此和式约束时的开放式提问不在本命题范围内。

参考 https://mathoverflow.net/questions/261217 及 https://arxiv.org/abs/2203.03242 (1.14)。
-/

namespace OMA.S_mo_261217_c2

noncomputable section

/-- 上升阶乘 (x)ₖ。 -/
def poch (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (x + i)

/-- 上升阶乘之比 (a)ₖ / (b)ₖ，其中 (1)ₖ = k!。 -/
def ratio (a b : ℝ) (k : ℕ) : ℝ := poch a k / poch b k

/-- Gauss 超几何级数 ₂F₁(a,b;c;z)。 -/
def F21 (a b c z : ℝ) : ℝ :=
  ∑' k : ℕ, ratio a c k * ratio b 1 k * z ^ k

/-- 广义超几何级数 ₄F₃(a,b,c,d;e,f,g;w)。 -/
def F43 (a b c d e f g w : ℝ) : ℝ :=
  ∑' k : ℕ, ratio a e k * ratio b f k * ratio c g k * ratio d 1 k * w ^ k

theorem main : ∀ (α : ℝ) (m n : ℕ), (∃ j : ℕ, α = j + 1 / 2) → 0 < m → 0 < n →
    (m : ℝ) + n = 2 * α + 2 → ∀ z : ℝ, 0 < z → z < 1 / 4 →
      F21 α (α + 1) m z * F21 α (α + 1) n z =
        F43 α (α + 1) (α + 1 / 2) (α + 1) (2 * α + 1) m n (4 * z * (1 - z)) := by
  sorry

end

end OMA.S_mo_261217_c2
