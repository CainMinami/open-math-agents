-- corrects: oeis-a204098
import Mathlib

/-!
# OEIS A204098 的正秩判据

https://oeis.org/A204098 给出的四次曲线可写为
Y² = (n²(1-X²)-4X)² + 4(1-X²)²。
这里使用它在 ℚ 上的 Weierstrass 模型。具体的双有理变换如下。

取 s = (1+X)/(1-X)，t = (n²-4X/(1-X²)+Y/(1-X²))/2，
则 s-1/s+t-1/t = n²。令 x = -st，y = (s-t)(x+1)/2，
得到 y² = x(x+1)² + n⁴x²/4。反过来，取
s = (n²x+2y)/(2(x+1))，t = (n²x-2y)/(2(x+1))，
X = (s-1)/(s+1)，Y = (1-X²)(t+1/t) 即得逆变换。
当 n > 0 时三次式的三个根互异。正秩用有理点群中存在无限阶点表述，
Mathlib 以 addOrderOf P = 0 表示 P 的加法阶为无穷。
-/

namespace OMA.S_oeis_a204098_c2

/-- 三条正有理边满足严格三角不等式，Heron 公式给出的面积为 1。 -/
def HasTriangle (n : ℕ) : Prop :=
  ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b > (n : ℚ) ∧
    (n : ℚ) + a > b ∧ (n : ℚ) + b > a ∧
    (a + b + n) * (-a + b + n) * (a - b + n) * (a + b - n) = 16

def curve (n : ℕ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 2 + (n : ℚ) ^ 4 / 4, 0, 1, 0⟩

theorem main :
    ∀ n : ℕ, 0 < n →
      (HasTriangle n ↔ ∃ P : (curve n).Point, addOrderOf P = 0) := by sorry

end OMA.S_oeis_a204098_c2
