-- corrects: mo-333425
import Mathlib

/-!
# 二次平面系统在 S² × S¹ 上的横截叶状结构

https://mathoverflow.net/questions/333425 第 2 问。采用 Deninger
（https://arxiv.org/abs/math/0204110 第 2 节）的相容性定义，流将叶映到叶，
允许叶随时间变化。这里给出否定回答，甚至可取全局光滑平凡化。
-/

namespace OMA.S_mo_333425_c2

open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E) 1
abbrev M := S × Circle
abbrev Coeff := Fin 6 → ℝ

/-- 按常数、x、y、x²、xy、y² 排列的六个实系数，齐次化到二次。 -/
def homog (a : Coeff) (u : E) : ℝ :=
  a 0 * u 2 ^ 2 + a 1 * u 0 * u 2 + a 2 * u 1 * u 2 +
  a 3 * u 0 ^ 2 + a 4 * u 0 * u 1 + a 5 * u 1 ^ 2

def horizontal (P Q : Coeff) (u : E) : E :=
  homog P u • EuclideanSpace.single 0 (1 : ℝ) +
  homog Q u • EuclideanSpace.single 1 (1 : ℝ)

/-- Poincaré 紧化。在单位球面上把齐次化后的 (P,Q,0) 正交投影到切平面。 -/
def compactification (P Q : Coeff) (x : S) : E :=
  horizontal P Q x - ⟪(x : E), horizontal P Q x⟫ • (x : E)

/-- 在 ℝ³ 和 ℂ 的嵌入坐标中写出提升场 X + ∂/∂θ 的两条微分方程。 -/
def Generates (P Q : Coeff) (Φ : Flow ℝ M) : Prop :=
  ∀ p : M, ∀ t : ℝ,
    HasDerivAt (fun s => ((Φ s p).1 : E)) (compactification P Q (Φ t p).1) t ∧
    HasDerivAt (fun s => ((Φ s p).2 : ℂ)) (Complex.I * ((Φ t p).2 : ℂ)) t

/-- 全局光滑乘积坐标给出叶状结构，固定第二坐标的叶微分同胚于 S²。 -/
abbrev Trivialization := Diffeomorph ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) M M ∞

def leaf (e : Trivialization) (z : Circle) : Set M := {p | (e p).2 = z}

/-- 对所有二次系统，提升场有唯一的全时流。存在由连通二维球面组成的光滑叶状结构，
沿流的横向导数处处非零，且每个时间映射把整片叶映满旋转后的叶。 -/
theorem main :
    ∀ P Q : Coeff, ∃ Φ : Flow ℝ M, Generates P Q Φ ∧
      (∀ Ψ : Flow ℝ M, Generates P Q Ψ → Ψ = Φ) ∧
      ∃ e : Trivialization,
        (∀ z : Circle, IsConnected (leaf e z)) ∧
        (∀ p : M, deriv (fun t : ℝ => ((e (Φ t p)).2 : ℂ)) 0 ≠ 0) ∧
        (∀ (t : ℝ) (z : Circle), Φ t '' leaf e z = leaf e (Circle.exp t * z)) := by
  sorry

end
end OMA.S_mo_333425_c2
