-- corrects: mo-236100
import Mathlib

/-!
# 仿射 Kähler 约化与 GIT 商
https://mathoverflow.net/questions/236100

用一个反例回答一般性问题。取光滑仿射平面 X = ℂ²，约化群 G = ℂˣ
在两坐标上的权为 1 和 −1，极大紧子群 K 是单位圆。原点为固定点，
要求 μ(0) = 0，这也是环境 Hermitian 内积给出的标准矩映射的归一化。

将仿射商视为 Spec(ℂ[X]^G) 的复点，赋予通常的复拓扑。问题中的
同胚须由零纤维的包含映射诱导。还考察原题末尾关于半稳定集的问题。
-/

namespace OMA.S_mo_236100_c2
noncomputable section
open scoped ContDiff ComplexConjugate

abbrev X := ℂ × ℂ

def act (a : ℂˣ) (p : X) : X := ((a : ℂ) * p.1, (a : ℂ)⁻¹ * p.2)

def generator (p : X) : X := (Complex.I * p.1, -Complex.I * p.2)

/-- 在常向量场上计算基本二形式 ω = Im h 的方向导数。 -/
def dOmega (h : X → X → X → ℂ) (p u v w : X) : ℝ :=
  deriv (fun t : ℝ => (h (p + t • u) v w).im) 0

/-- 第二个向量变量复线性。常向量场的 Lie 括号为零，故循环和就是 dω。 -/
structure InvariantKahler (h : X → X → X → ℂ) : Prop where
  smooth : ∀ u v, ContDiff ℝ ∞ (fun p => h p u v)
  add_right : ∀ p u v w, h p u (v + w) = h p u v + h p u w
  smul_right : ∀ p u (c : ℂ) v, h p u (c • v) = c * h p u v
  hermitian : ∀ p u v, h p u v = conj (h p v u)
  positive : ∀ p v, v ≠ 0 → 0 < (h p v v).re
  closed : ∀ p u v w, dOmega h p u v w + dOmega h p v w u + dOmega h p w u v = 0
  invariant : ∀ a : ℂˣ, Complex.normSq (a : ℂ) = 1 →
    ∀ p u v, h (act a p) (act a u) (act a v) = h p u v

/-- 用圆群的标准生成元把 Lie 代数的对偶识别为 ℝ，取 dμ = −ι_ξ ω。 -/
structure NormalizedMoment (h : X → X → X → ℂ) (μ : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ μ
  normalized : μ 0 = 0
  invariant : ∀ a : ℂˣ, Complex.normSq (a : ℂ) = 1 → ∀ p, μ (act a p) = μ p
  equation : ∀ p v, HasDerivAt (fun t : ℝ => μ (p + t • v)) (h p v (generator p)).im 0

def coord : Subalgebra ℂ (X → ℂ) :=
  Algebra.adjoin ℂ {fun p : X => p.1, fun p : X => p.2}

def invAlg : Subalgebra ℂ (X → ℂ) where
  carrier := {f | f ∈ coord ∧ ∀ a p, f (act a p) = f p}
  mul_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, k⟩
    exact ⟨coord.mul_mem hf hg, fun a p => congrArg₂ (· * ·) (h a p) (k a p)⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, k⟩
    exact ⟨coord.add_mem hf hg, fun a p => congrArg₂ (· + ·) (h a p) (k a p)⟩
  algebraMap_mem' := fun r => ⟨coord.algebraMap_mem r, fun _ _ => rfl⟩

/-- 不变量环的复值特征，拓扑由所有正则函数的取值诱导。 -/
abbrev GIT := invAlg →ₐ[ℂ] ℂ

scoped instance : TopologicalSpace GIT :=
  TopologicalSpace.induced (fun χ : GIT => fun f : invAlg => χ f) inferInstance

def gitPoint (p : X) : GIT :=
  (Pi.evalAlgHom ℂ (fun _ : X => ℂ) p).comp invAlg.val

/-- 零纤维上的 K 轨道等价关系。 -/
def orbit (μ : X → ℝ) : Setoid {p : X // μ p = 0} :=
  Setoid.ker (fun p => {q : X | ∃ a : ℂˣ, Complex.normSq (a : ℂ) = 1 ∧ act a p.val = q})

/-- 由包含映射诱导的比较映射。 -/
def comparison (μ : X → ℝ) : Quotient (orbit μ) → GIT :=
  Quotient.lift (fun p => gitPoint p.val) (by
    intro p q hpq
    change {r : X | ∃ a : ℂˣ, Complex.normSq (a : ℂ) = 1 ∧ act a p.val = r} =
      {r : X | ∃ a : ℂˣ, Complex.normSq (a : ℂ) = 1 ∧ act a q.val = r} at hpq
    have hm : q.val ∈ {r : X | ∃ a : ℂˣ, Complex.normSq (a : ℂ) = 1 ∧ act a p.val = r} := by
      rw [hpq]
      exact ⟨1, by simp, by simp [act]⟩
    obtain ⟨a, _, ha⟩ := hm
    apply AlgHom.ext
    intro f
    change f.val p.val = f.val q.val
    rw [← ha, f.property.2 a p.val])

/-- 存在非常系数的 Kähler 度量和归一化矩映射，零纤维含有两坐标均非零的点，
但仍有点的复轨道闭包不与零纤维相交，且其 GIT 像被遗漏，故比较映射不是同胚。 -/
theorem main : ∃ (h : X → X → X → ℂ) (μ : X → ℝ),
    InvariantKahler h ∧ NormalizedMoment h μ ∧
    (∃ p q v, h p v v ≠ h q v v) ∧
    (∃ p : X, p.1 * p.2 ≠ 0 ∧ μ p = 0) ∧
    (∃ p : X, (∀ q ∈ closure (Set.range (fun a : ℂˣ => act a p)), μ q ≠ 0) ∧
      gitPoint p ∉ Set.range (comparison μ)) ∧
    ¬ ∃ e : Quotient (orbit μ) ≃ₜ GIT, ∀ x, e x = comparison μ x := by sorry

end
end OMA.S_mo_236100_c2
