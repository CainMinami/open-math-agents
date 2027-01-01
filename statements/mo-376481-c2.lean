-- corrects: mo-376481
import Mathlib

/-!
# 矩形上二元多项式非负的半正定判据

MathOverflow 376481。对任意有限的满支撑正测度（例如矩形上的面积测度），
取任意有限组单项式，构造以原多项式为权的矩矩阵。每个矩阵的元素都是
原多项式系数的线性函数。若用面积测度，单项式 x^r y^s 的矩为
((b^(r+1) - a^(r+1))/(r+1)) * ((d^(s+1) - c^(s+1))/(s+1))。
所有这些矩阵半正定当且仅当原多项式在整个闭矩形上非负。
这是可数族有限维半正定条件，不主张存在统一的有限阶截断。
-/

namespace OMA.S_mo_376481_c2
open MeasureTheory MvPolynomial
noncomputable section

abbrev Box (a b c d : ℝ) := Set.Icc a b × Set.Icc c d
abbrev Exp₂ := Fin 2 →₀ ℕ

def coords {a b c d : ℝ} (z : Box a b c d) : Fin 2 → ℝ := ![z.1.val, z.2.val]

def mono {a b c d : ℝ} (i : Exp₂) (z : Box a b c d) : ℝ :=
  eval (coords z) (monomial i (1 : ℝ))

def momentMatrix {a b c d : ℝ} (μ : Measure (Box a b c d))
    (g : MvPolynomial (Fin 2) ℝ) (s : Finset Exp₂) : Matrix s s ℝ :=
  Matrix.of fun i j => ∫ z, eval (coords z) g * mono i.val z * mono j.val z ∂μ

theorem main :
    ∀ (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (μ : Measure (Box a b c d)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (g : MvPolynomial (Fin 2) ℝ),
    (∀ z : Box a b c d, 0 ≤ eval (coords z) g) ↔
      ∀ s : Finset Exp₂, (momentMatrix μ g s).PosSemidef := by sorry

end
end OMA.S_mo_376481_c2
