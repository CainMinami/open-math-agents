-- corrects: mo-312208
import Mathlib

/-!
# 判别式为 225 的四次域的 Bhargava 参数
原题 https://mathoverflow.net/questions/312208 中取生成元的倒数 r，
故使用 4 X⁴ - 6 X³ + 5 X² - 3 X + 1 的倒序多项式。
按 Bhargava, Higher composition laws III, §3.2 的乘法刻画，
在整基下比较 1 ∧ X ∧ Y ∧ XY 与二次映射的行列式，按式 (18) 取列序 (B,A)。
该恒等式给出决定四次环的全部十五个二阶子式。
-/

namespace OMA.S_mo_312208_c2

open NumberField Module

def A (_x y z : ℤ) : ℤ := y^2 + y*z - z^2
def B (x _y z : ℤ) : ℤ := x^2 + x*z + z^2

def Parametrizes (K : Type) [Field K] [NumberField K]
    (P Q : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ b : Basis (Fin 4) ℤ (𝓞 K), b 0 = 1 ∧
    ∀ x y z u v w : ℤ, ∃ c i j k : ℤ,
      (x • b 1 + y • b 2 + z • b 3) * (u • b 1 + v • b 2 + w • b 3) =
        c • b 0 + i • b 1 + j • b 2 + k • b 3 ∧
      Matrix.det !![x,u,i; y,v,j; z,w,k] = Q x y z * P u v w - P x y z * Q u v w

theorem main : ∀ (K : Type) [Field K] [NumberField K], NumberField.discr K = 225 →
    ∀ r : K, r^4 - 3*r^3 + 5*r^2 - 6*r + 4 = 0 →
    ∀ d : Basis (Fin 4) ℚ K, ⇑d = ![1,r,r^2,r^3] → Parametrizes K A B := by sorry

end OMA.S_mo_312208_c2
