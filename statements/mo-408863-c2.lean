-- corrects: mo-408863
import Mathlib

/-!
MathOverflow 408863. 整系数二元三次型的特殊代表元。

给出只用原三次型的取值判定等价性的充要条件，并分别回答三个
允许的判别式同余类是否足以保证存在这种代表元。
-/

namespace OMA.S_mo_408863_c2

def cubic (p q r s x y : ℤ) : ℤ :=
  p*x^3 + 3*q*x^2*y + 3*r*x*y^2 + s*y^3

def disc (p q r s : ℤ) : ℤ :=
  (p*s - q*r)^2 - 4*(p*r - q^2)*(q*s - r^2)

/-- 行向量右乘矩阵。将行列式乘到等式左侧。 -/
def hasSpecial (p q r s : ℤ) : Prop :=
  ∃ t u w a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧
    ∀ x y : ℤ, (a*d - b*c) * cubic p q r s x y =
      cubic t u u w (x*a + y*c) (x*b + y*d)

theorem main :
    (∀ p q r s : ℤ, hasSpecial p q r s ↔
      ∃ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧
        cubic p q r s (a-c) (b-d) = cubic p q r s a b - cubic p q r s c d) ∧
    (∃ p q r s : ℤ, disc p q r s % 4 = 1 ∧ ¬ hasSpecial p q r s) ∧
    (∃ p q r s : ℤ, disc p q r s % 16 = 0 ∧ ¬ hasSpecial p q r s) ∧
    (∃ p q r s : ℤ, disc p q r s % 16 = 4 ∧ ¬ hasSpecial p q r s) := by sorry

end OMA.S_mo_408863_c2
