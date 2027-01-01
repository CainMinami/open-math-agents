-- corrects: mo-451001
import Mathlib

/-!
MathOverflow 451001, https://mathoverflow.net/questions/451001

原题询问这样的轨道是否存在。这里采用 Auslander–Yorke 意义的混沌，
要求拓扑传递性与初值敏感性。每条前向尾轨都稠密，代数恒等式则在
所有实数时刻成立，因而在任意有限时间区间上也成立。四个坐标均有变化。
整除条件保留了原题求和式中每个变量的指数下界 1。
-/

namespace OMA.S_mo_451001_c2

open MvPolynomial Set Filter

abbrev State := Fin 4 → ℝ
abbrev Poly := MvPolynomial (Fin 4) ℝ

def Solves (F : Fin 4 → Poly) (γ : ℝ → State) (t : ℝ) : Prop :=
  HasDerivAt γ (fun i => eval (γ t) (F i)) t

def OrbitIn (F : Fin 4 → Poly) (A : Set State) (γ : ℝ → State) : Prop :=
  ∀ t, Solves F γ t ∧ γ t ∈ A

/-- 紧不变集，且一致吸引其某个开邻域中的所有初值。 -/
def Attractor (F : Fin 4 → Poly) (A : Set State) : Prop :=
  IsCompact A ∧ (∀ x ∈ A, ∃ γ, OrbitIn F A γ ∧ γ 0 = x) ∧
  ∃ (U : Set State) (φ : State → ℝ → State), IsOpen U ∧ A ⊆ U ∧
    (∀ x ∈ U, φ x 0 = x ∧ ∀ t ≥ 0, Solves F (φ x) t) ∧
    ∀ V : Set State, IsOpen V → A ⊆ V → ∀ᶠ t in atTop, ∀ x ∈ U, φ x t ∈ V

/-- 每个相对邻域内都有两个不同初值，两条轨道在任意晚的共同观测时刻
仍可分离超过一个固定的正距离。 -/
def Sensitive (F : Fin 4 → Poly) (A : Set State) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ∀ δ : ℝ, 0 < δ →
    ∃ α β, OrbitIn F A α ∧ OrbitIn F A β ∧ α 0 ≠ β 0 ∧
      dist (α 0) x < δ ∧ dist (β 0) x < δ ∧
      ∀ T : ℝ, ∃ t ≥ T, ε < dist (α t) (β t)

/-- 多项式微分方程的混沌轨道，能否在原方程的坐标中满足非平凡的多项式关系？ -/
theorem main :
    ∃ (F : Fin 4 → Poly) (A : Set State) (γ : ℝ → State) (P : Poly),
      Attractor F A ∧ Sensitive F A ∧ OrbitIn F A γ ∧
      (∀ T : ℝ, closure (γ '' Ici T) = A) ∧
      P ≠ 0 ∧ (∀ t, eval (γ t) P = 0) ∧ (∀ x ∈ A, eval x P = 0) ∧
      (∀ i, X i ∣ P ∧ ∀ j, X i ∣ F j) ∧
      (∀ x ∈ A, ∀ i, 0 < x i) ∧
      (∀ i, ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i) := by sorry

end OMA.S_mo_451001_c2
