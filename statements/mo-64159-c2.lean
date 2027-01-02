-- corrects: mo-64159
import Mathlib

/-!
# Algebraic plane curves and their tangent curves

MathOverflow 64159, https://mathoverflow.net/questions/64159

两种表述都要求总次数恰好降低一次，且两条曲线在仿射平面上有公共点。
为使所得方程仍定义曲线，输入次数至少为二。

按 Felipe Voloch 的回答与 quim 的评论，允许带重数的方程。将原式交叉相乘，
所得梯度行列式条件对所有输入都能实现。二次时可在光滑点取切线，若所有点
均为奇点则取过任一零点的直线。更高次时取直线方程的相应次幂。
在奇点处，行列式为零只表示梯度线性相关，不能据此断言两条光滑曲线相切。

若按原式要求每个交点处的两个分母都非零，则二次曲线 x² − 1 = 0 已给出反例。
-/

namespace OMA.S_mo_64159_c2

open MvPolynomial

theorem main :
    (∀ f : MvPolynomial (Fin 2) ℂ, 2 ≤ f.totalDegree →
      ∃ g : MvPolynomial (Fin 2) ℂ, g.totalDegree + 1 = f.totalDegree ∧
        (∃ p : Fin 2 → ℂ, eval p f = 0 ∧ eval p g = 0) ∧
        ∀ p : Fin 2 → ℂ, eval p f = 0 → eval p g = 0 →
          eval p (pderiv 0 f) * eval p (pderiv 1 g) =
          eval p (pderiv 1 f) * eval p (pderiv 0 g)) ∧
    (∃ f : MvPolynomial (Fin 2) ℂ, f.totalDegree = 2 ∧
      ¬ ∃ g : MvPolynomial (Fin 2) ℂ, g.totalDegree = 1 ∧
        (∃ p : Fin 2 → ℂ, eval p f = 0 ∧ eval p g = 0) ∧
        ∀ p : Fin 2 → ℂ, eval p f = 0 → eval p g = 0 →
          eval p (pderiv 0 g) ≠ 0 ∧ eval p (pderiv 1 g) ≠ 0 ∧
          eval p (pderiv 0 f) / eval p (pderiv 0 g) =
          eval p (pderiv 1 f) / eval p (pderiv 1 g)) := by sorry

end OMA.S_mo_64159_c2
