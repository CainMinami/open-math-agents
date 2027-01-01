-- corrects: mo-83911
import Mathlib

/-!
MathOverflow 83911，Question 1，原帖明确提出的三阶情形。
https://mathoverflow.net/questions/83911

取代数闭域 ℂ。“表现良好”指在定义域内按实 Fréchet 意义可微。
函数用全空间上的代表书写，所有条件仅约束集合内的值。
要求三次迭代为恒等且映射本身非恒等，因此阶恰为三。
“最大”指按包含关系大于等于所有可行定义域。
在无限域 ℂ 上，对每个标量代入后相等，等价于逐项的多项式恒等式。
不要求 σ 保持特征空间、与输入矩阵交换或在换基下等变。
-/

namespace OMA.S_mo_83911_c2

open Matrix
open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def Admissible (S : Set Mat) : Prop :=
  ∃ f : Mat → Mat, Set.MapsTo f S S ∧
    (∀ A ∈ S, DifferentiableWithinAt ℝ f S A) ∧
    (∀ A ∈ S, f (f (f A)) = A) ∧
    (∃ A ∈ S, f A ≠ A) ∧
    ∀ A ∈ S, ∀ x : ℂ,
      (x • (1 : Mat) - A) * (x • (1 : Mat) - f A) * (x • (1 : Mat) - f (f A)) =
        (x • (1 : Mat) - A).det • (1 : Mat)

theorem main : ∃ S : Set Mat, Admissible S ∧ ∀ T : Set Mat, Admissible T → T ⊆ S := by
  sorry

end OMA.S_mo_83911_c2
