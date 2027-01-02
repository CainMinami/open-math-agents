-- corrects: mo-317257
import Mathlib

/-!
MathOverflow 317257. 用 Darboux 图册表述任意实辛流形。每个点的形式存为该点
首选坐标下的外代数元素，换到同一张图后检验所有标量分量的光滑性。
图间过渡保持标准二形式及其逆配对，因而无需全局标架。

取 [A,B] = AB - BA。为保持原题三式，Λ 取 ∑ ι_{∂p} ι_{∂q}，
即 Tseng–Yau (arXiv:0909.5418, §2) 的 Λ 的负值。若用通常的逆矩阵
并对所有有序对求和，系数是 -1/2。原帖的无系数双和与第一式不相容。
-/

noncomputable section
open scoped ContDiff
namespace OMA.S_mo_317257_c2

abbrev Index (n : ℕ) := Fin n ⊕ Fin n
abbrev Model (n : ℕ) := Index n → ℝ
abbrev Fiber (n : ℕ) := ExteriorAlgebra ℝ (Model n)

variable {n : ℕ}

/-- 在坐标中，向量和余向量都用分量列表示。 -/
def unitVec (i : Index n) : Model n := Pi.single i 1

def omega (n : ℕ) : Fiber n :=
  ∑ i : Fin n, ExteriorAlgebra.ι ℝ (unitVec (.inl i)) *
    ExteriorAlgebra.ι ℝ (unitVec (.inr i))

def interior (i : Index n) : Module.End ℝ (Fiber n) :=
  CliffordAlgebra.contractLeft (LinearMap.proj i)

def lower (n : ℕ) : Module.End ℝ (Fiber n) :=
  ∑ i : Fin n, interior (.inl i) * interior (.inr i)

/-- 标准辛矩阵的逆在两个余向量上的取值。 -/
def poisson (v : Model n) : Module.Dual ℝ (Model n) :=
  ∑ i : Fin n, (v (.inr i) • LinearMap.proj (R := ℝ) (.inl i) -
    v (.inl i) • LinearMap.proj (R := ℝ) (.inr i))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- 从 y 图的余向量分量变换到 x 图，在 z 点取过渡映射微分的转置。 -/
def pull (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (x y z : M) : Module.End ℝ (Model n) :=
  let D := fderiv ℝ ((chartAt (Model n) y) ∘ (chartAt (Model n) x).symm)
    (chartAt (Model n) x z)
  LinearMap.pi fun i => ∑ j : Index n, D (unitVec i) j • LinearMap.proj j

/-- 所有首选图组成 Darboux 覆盖。标准形式在各图内有常系数，闭且非退化。
同时写出同一辛换图条件在二形式和逆双向量上的表达。 -/
def Darboux (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] : Prop :=
  ∀ x y z : M, z ∈ (chartAt (Model n) x).source → z ∈ (chartAt (Model n) y).source →
    ExteriorAlgebra.map (pull n x y z) (omega n) = omega n ∧
    ∀ v w, poisson (pull n x y z v) (pull n x y z w) = poisson v w

/-- 光滑非齐次微分形式，即余切外代数丛的光滑截面。纤维有限维，
可用全部线性泛函检验局部系数的光滑性。 -/
def forms (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] :
    Submodule ℝ (M → Fiber n) where
  carrier := {a | ∀ (x : M) (f : Module.Dual ℝ (Fiber n)),
    ContDiffOn ℝ ∞ (fun u : Model n =>
      let z := (chartAt (Model n) x).symm u
      f (ExteriorAlgebra.map (pull n x z z) (a z))) (chartAt (Model n) x).target}
  zero_mem' := by
    intro x f
    simp only [Pi.zero_apply, map_zero]
    exact contDiffOn_const
  add_mem' := by
    intro a b ha hb x f
    simp only [Pi.add_apply, map_add]
    exact (ha x f).add (hb x f)
  smul_mem' := by
    intro c a ha x f
    simp only [Pi.smul_apply, map_smul]
    exact (ha x f).const_smul c

/-- 三个光滑形式空间上的线性自同态由楔乘、逆辛张量收缩和逐次权重
刻画，满足 sl₂ 关系。 -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
      [IsManifold (modelWithCornersSelf ℝ (Model n)) ∞ M], Darboux n M →
    ∃ L Λ H : Module.End ℝ (forms n M),
      (∀ (a : forms n M) (x : M), (L a).val x = omega n * a.val x) ∧
      (∀ (a : forms n M) (x : M), (Λ a).val x = lower n (a.val x)) ∧
      (∀ (a : forms n M) (x : M) (k : ℕ), a.val x ∈ ⋀[ℝ]^k (Model n) →
        (H a).val x = ((n : ℝ) - k) • a.val x) ∧
      L * Λ - Λ * L = H ∧ L * H - H * L = (2 : ℝ) • L ∧
      Λ * H - H * Λ = (-2 : ℝ) • Λ := by
  sorry

end OMA.S_mo_317257_c2
