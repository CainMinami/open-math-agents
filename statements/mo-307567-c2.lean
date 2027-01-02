-- corrects: mo-307567
import Mathlib

/-!
# 正方形与相邻 L 形区域的多项式分离

原题 https://mathoverflow.net/questions/307567

对每个充分小的正 ε，所有满足条件的实二元多项式的总次数至少为
1 / (4 √ε)，并且存在总次数至多为 40000 / √ε 的例子。
这两个界给出最小总次数的渐近阶 Θ(1 / √ε)。
-/

namespace OMA.S_mo_307567_c2

def Separates (ε : ℝ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    (x ≤ ε ∨ y ≤ ε) → MvPolynomial.eval ![x, y] p ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x y : ℝ, x ∈ Set.Icc (2 * ε) 1 → y ∈ Set.Icc (2 * ε) 1 →
    2 ≤ MvPolynomial.eval ![x, y] p)

theorem main : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 12 →
    (∀ p : MvPolynomial (Fin 2) ℝ, Separates ε p →
      1 / 4 ≤ (p.totalDegree : ℝ) * Real.sqrt ε) ∧
    (∃ p : MvPolynomial (Fin 2) ℝ, Separates ε p ∧
      (p.totalDegree : ℝ) * Real.sqrt ε ≤ 40000) := by sorry

end OMA.S_mo_307567_c2
