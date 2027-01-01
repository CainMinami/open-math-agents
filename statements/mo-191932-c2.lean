-- corrects: mo-191932
import Mathlib

/-!
# Choudhry 七次幂问题中的四次条件与两张二次曲面
原题 https://mathoverflow.net/questions/191932

按原帖取 X = (a,b,2t)，Y = (c,d,t)，其中
(a,b,c,d,t) = (u₁u₂,u₃u₄,2u₁u₄,u₂u₃,u₅)。于是 cd = 2ab，
故两组三数的积相等。原题问代换后的第二个条件能否按 Elkies 的方法分解。

在射影坐标 [a:b:w:t] 中取 w = c+d，则 c²+d² = w²-4ab。
下面给出有理参数 m 的两张二次曲面。用齐次坐标写等式，允许零向量。
第一项保证对每个 m 两个二次型线性无关。第二项给出四次式的乘积差分解。
第三项直接对原帖的所有参数断言双向等价。最后一项刻画哪些有理交点
能提升回原参数，保留投影中丢失的 (c-d)² 信息。这里不推断有无穷多本原解。
-/

namespace OMA.S_mo_191932_c2

def Q (a b t : ℚ) : ℚ :=
  2 * (a ^ 4 + b ^ 4 + t ^ 4) - 5 * (a ^ 2 + b ^ 2 + t ^ 2) ^ 2

def D (a b : ℚ) : ℚ := 3 * (a ^ 2 - b ^ 2)

def H (a b w t : ℚ) : ℚ := 3 * (w ^ 2 - 4 * a * b) + 5 * t ^ 2

def V (a b t : ℚ) : ℚ := 3 * (a ^ 2 + b ^ 2) + 4 * t ^ 2

def quadric₁ (m a b w t : ℚ) : ℚ := H a b w t - D a b - m * V a b t

/-- 第二张曲面是与 w 无关的二次锥面，允许特殊参数处退化。 -/
def quadric₂ (m a b t : ℚ) : ℚ := 40 * t ^ 2 - 2 * m * D a b - m ^ 2 * V a b t

def onBoth (m a b w t : ℚ) : Prop :=
  quadric₁ m a b w t = 0 ∧ quadric₂ m a b t = 0

theorem main :
    (∀ m x y : ℚ, (∀ a b w t : ℚ,
      x * quadric₁ m a b w t + y * quadric₂ m a b t = 0) → x = 0 ∧ y = 0) ∧
    (∀ a b c d t m : ℚ, c * d = 2 * a * b →
      3 * (Q c d t - Q a b (2 * t)) =
        V a b t * quadric₂ m a b t -
        (H a b (c + d) t + D a b + m * V a b t) * quadric₁ m a b (c + d) t) ∧
    (∀ u₁ u₂ u₃ u₄ u₅ : ℚ,
      Q (u₁ * u₂) (u₃ * u₄) (2 * u₅) = Q (2 * u₁ * u₄) (u₂ * u₃) u₅ ↔
        ∃ m : ℚ, onBoth m (u₁ * u₂) (u₃ * u₄) (2 * u₁ * u₄ + u₂ * u₃) u₅) ∧
    (∀ a b w t : ℚ,
      (∃ u₁ u₂ u₃ u₄ : ℚ, u₁ * u₂ = a ∧ u₃ * u₄ = b ∧
        2 * u₁ * u₄ + u₂ * u₃ = w ∧
        Q a b (2 * t) = Q (2 * u₁ * u₄) (u₂ * u₃) t) ↔
      (∃ m : ℚ, onBoth m a b w t) ∧ (∃ v : ℚ, v ^ 2 = w ^ 2 - 8 * a * b)) := by
  sorry

end OMA.S_mo_191932_c2
