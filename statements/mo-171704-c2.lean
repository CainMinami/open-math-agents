-- corrects: mo-171704
import Mathlib

/-!
# 分布时间导数的链式法则

原题 https://mathoverflow.net/questions/171704/chain-rule-for-distributional-derivative

这里采用提问中等式在 V* 中成立的全局解释。空间变量属于有限维实空间的开集 Ω，
取 Gelfand 三元组 V = H¹(Ω) ⊂ H = L²(Ω) ⊂ V*，其中 V* 是 V 的连续对偶。
在整条实线上 V* 就是 H⁻¹(ℝ)。H¹ 用函数及其各弱偏导的图表示，取有限乘积的
最大范数，与通常的 Sobolev 范数等价。H 通过实内积嵌入 V*。

问题是乘子条件能否保证逐点复合 f(u) 有 V* 值的分布时间导数，且满足给定的
对偶公式。复合的 V* 值表示须在空间光滑紧支撑测试函数上与逐点复合相符，
若复合属于 H 则须与 H 的标准嵌入一致。原题没有假设 Ω 测度有限，也没有
假设 f(0) = 0。这里讨论 f(u) 本身，减去 f(0) 后再求导是另一个问题。
-/

noncomputable section
namespace OMA.S_mo_171704_c2

open MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι]

abbrev Test (Ω : Set E) :=
  {ψ : E → ℝ // ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω}

abbrev H (μ : Measure E) (Ω : Set E) := Lp ℝ 2 (μ.restrict Ω)

variable (μ : Measure E) [IsLocallyFiniteMeasure μ] (Ω : Set E) (b : Module.Basis ι ℝ E)

def testValue (ψ : Test Ω) : H μ Ω :=
  MemLp.toLp ψ.val (ψ.property.1.continuous.memLp_of_hasCompactSupport ψ.property.2.1)

def testPartial (ψ : Test Ω) (i : ι) : H μ Ω :=
  MemLp.toLp (fun x => fderiv ℝ ψ.val x (b i))
    (((ψ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (ψ.property.2.1.fderiv_apply ℝ (b i)))

/-- 分部积分恒等式刻画每一坐标的弱偏导。 -/
def H1 : Submodule ℝ (H μ Ω × (ι → H μ Ω)) where
  carrier := {p | ∀ (ψ : Test Ω) (i : ι),
    inner ℝ (testPartial μ Ω b ψ i) p.1 = -inner ℝ (testValue μ Ω ψ) (p.2 i)}
  zero_mem' := by intro ψ i; simp
  add_mem' := by
    intro p q hp hq ψ i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right, hp ψ i, hq ψ i]
    ring
  smul_mem' := by
    intro a p hp ψ i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_right, hp ψ i, mul_neg]

abbrev V := ↥(H1 μ Ω b)
abbrev Vstar := V μ Ω b →L[ℝ] ℝ

def inclusion : V μ Ω b →L[ℝ] H μ Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (H1 μ Ω b).subtypeL

def pivot (h : H μ Ω) : Vstar μ Ω b :=
  (innerSL ℝ h).comp (inclusion μ Ω b)

abbrev timeMeasure (T : ℝ) := (volume : Measure ℝ).restrict (Set.Ioo 0 T)

/-- 时间变量取 Bochner L²，值域使用自身的赋范群结构。 -/
abbrev TimeL2 {F : Type} [NormedAddCommGroup F] (T : ℝ) (z : ℝ → F) : Prop :=
  MemLp z 2 (timeMeasure T)

/-- 在 V* 中对时间变量求分布导数。 -/
def WeakTimeDeriv (T : ℝ) (z d : ℝ → Vstar μ Ω b) : Prop :=
  ∀ φ : Test (Set.Ioo 0 T),
    (∫ t, deriv φ.val t • z t ∂timeMeasure T) = -(∫ t, φ.val t • d t ∂timeMeasure T)

/-- w 是 f'(u)v 在 Bochner 空间中的代表。 -/
def ProductRep (T : ℝ) (f : ℝ → ℝ) (u v w : ℝ → V μ Ω b) : Prop :=
  TimeL2 T w ∧
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ.restrict Ω,
      inclusion μ Ω b (w t) x = deriv f (inclusion μ Ω b (u t) x) * inclusion μ Ω b (v t) x

/-- 复合的对偶表示。第二项固定有边界时 L² 函数在整个 V 上的作用。 -/
def Represents (g : E → ℝ) (z : Vstar μ Ω b) : Prop :=
  (∀ (ψ : Test Ω) (v : V μ Ω b), inclusion μ Ω b v = testValue μ Ω ψ →
    z v = ∫ x in Ω, g x * ψ.val x ∂μ) ∧
  ∀ h : H μ Ω, (⇑h) =ᵐ[μ.restrict Ω] g → z = pivot μ Ω b h

def LocalL1 {F : Type} [NormedAddCommGroup F] (T : ℝ) (z : ℝ → F) : Prop :=
  LocallyIntegrableOn z (Set.Ioo 0 T) volume

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
      (Ω : Set E), IsOpen Ω →
    ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ E) (T : ℝ), 0 < T →
    ∀ (u : ℝ → V μ Ω b) (u' : ℝ → Vstar μ Ω b),
      TimeL2 T u → TimeL2 T u' →
      WeakTimeDeriv μ Ω b T (fun t => pivot μ Ω b (inclusion μ Ω b (u t))) u' →
    ∀ (f : ℝ → ℝ), Differentiable ℝ f → (∃ M : ℝ, ∀ s, |deriv f s| ≤ M) →
      (∀ v, TimeL2 T v → ∃ w, ProductRep μ Ω b T f u v w) →
    ∃ z d : ℝ → Vstar μ Ω b,
      LocalL1 T z ∧
      (∀ᵐ t ∂timeMeasure T, Represents μ Ω b (fun x => f (inclusion μ Ω b (u t) x)) (z t)) ∧
      TimeL2 T d ∧ WeakTimeDeriv μ Ω b T z d ∧
      ∀ v w, TimeL2 T v → ProductRep μ Ω b T f u v w →
        (∫ t, d t (v t) ∂timeMeasure T) = ∫ t, u' t (w t) ∂timeMeasure T := by
  sorry

end OMA.S_mo_171704_c2
