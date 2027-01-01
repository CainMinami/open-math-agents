-- corrects: mo-455541
import Mathlib

/-!
MathOverflow 455541. 在检验点要求线性无关。全局截面是实光滑的 (1,0) 型，
不要求全纯或处处无零点。每个纤维用该点的首选坐标图表示。
-/
namespace OMA.S_mo_455541_c2
open scoped Manifold ContDiff
noncomputable section
abbrev E (n : ℕ) := Fin n → ℂ
abbrev Dual (n : ℕ) := E n →L[ℂ] ℂ
abbrev Coeff (p n : ℕ) := Matrix (Fin p → Fin n) (Fin p → Fin n) ℂ

variable {n p q : ℕ} {X : Type} [TopologicalSpace X]

def change [ChartedSpace (E n) X] (a b : X) : E n → E n :=
  chartAt (E n) b ∘ (chartAt (E n) a).symm

def jac [ChartedSpace (E n) X] (a b y : X) : E n →L[ℂ] E n :=
  fderiv ℂ (change (n := n) a b) (chartAt (E n) a y)

def SmoothSection [ChartedSpace (E n) X] (s : X → Dual n) : Prop :=
  ∀ a : X, ContDiffOn ℝ ∞ (fun z : E n =>
    let y := (chartAt (E n) a).symm z
    (s y).comp (jac a y y)) (chartAt (E n) a).target

/- 有序多重指标允许冗余。两个行列式分别将两组变量交替化。
在任一坐标图中对任意两组常向量求值，所得函数须为实光滑。 -/
def evalForm (A : Coeff p n) (u v : Fin p → E n) : ℂ :=
  ∑ a, ∑ b, A a b * ((Matrix.of fun i j => u j (a i)).det *
    star (Matrix.of fun i j => v j (b i)).det)

def SmoothForm [ChartedSpace (E n) X] (A : X → Coeff p n) : Prop :=
  ∀ (a : X) (u v : Fin p → E n), ContDiffOn ℝ ∞ (fun z : E n =>
    let y := (chartAt (E n) a).symm z
    evalForm (A y) (fun j => jac a y y (u j)) (fun j => jac a y y (v j)))
    (chartAt (E n) a).target

def minor (a : Fin p → Fin (p+q)) (t : Fin q → Dual (p+q)) : ℂ :=
  (Matrix.of (Fin.addCases (fun k j => if a k = j then (1 : ℂ) else 0)
    (fun k j => t k (Pi.single j 1)))).det

/- 采用配对的正体积基，故顶次楔积的系数为两个行列式的共轭乘积之和。 -/
def positive (A : Coeff p (p+q)) (t : Fin q → Dual (p+q)) : Prop :=
  let z := ∑ a, ∑ b, A a b * (minor a t * star (minor b t))
  z.im = 0 ∧ 0 < z.re

def pointwise (A : X → Coeff p (p+q)) : Prop :=
  ∀ x (t : Fin q → Dual (p+q)), LinearIndependent ℂ t → positive (A x) t

def globalTests [ChartedSpace (E (p+q)) X] (A : X → Coeff p (p+q)) : Prop :=
  ∀ s : Fin q → X → Dual (p+q), (∀ j, SmoothSection (s j)) →
    ∀ x, LinearIndependent ℂ (fun j => s j x) → positive (A x) (fun j => s j x)

theorem main : ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (E (p+q)) X]
      [IsManifold 𝓘(ℂ, E (p+q)) ∞ X],
      (∀ (x : X) (t : Dual (p+q)), ∃ s : X → Dual (p+q), SmoothSection s ∧ s x = t) ∧
      ∀ A : X → Coeff p (p+q), SmoothForm A → (pointwise A ↔ globalTests A) := by sorry

end
end OMA.S_mo_455541_c2
