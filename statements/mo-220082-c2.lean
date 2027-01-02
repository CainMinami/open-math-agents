-- corrects: mo-220082
import Mathlib

namespace OMA.S_mo_220082_c2

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

/-!
https://mathoverflow.net/questions/220082
用圆球的两张复坐标图描述旋量。两图的坐标满足 w = 1/z，度量为
λ² |dz|²，λ = 2/(1+|z|²)。正交标架中的切向量分量变换为
- conj(z)/z，故取其平方根 i conj(z)/|z| 及共轭作为两个半旋量的变换。
-/

abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def chart (b : Bool) (z : ℂ) : Sphere2 :=
  let r := z.re ^ 2 + z.im ^ 2
  let s : ℝ := if b then -1 else 1
  ⟨!₂[2 * z.re / (1+r), s * 2 * z.im / (1+r), s * (1-r) / (1+r)], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hd : 0 < 1 + r := by unfold r; positivity
    apply Real.sqrt_eq_one.mpr
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases b <;> simp [s] <;> field_simp <;> unfold r <;> ring⟩

abbrev Patch := Bool × Bool

/-- 两个布尔指标分别选择坐标图和手征性。每个标架的分量只在自己的图内读取，
在另一极的任意延拓不影响下面的空间。相容条件由 SmoothSpinor 给出。 -/
abbrev Spinor := Sphere2 → Patch → ℂ

def localSpinor (ψ : Spinor) (k : Patch) (z : ℂ) : ℂ := ψ (chart k.1 z) k

def spinTransition (c : Bool) (z : ℂ) : ℂ :=
  let g := Complex.I * conj z / (‖z‖ : ℂ)
  if c then conj g else g

def SmoothSpinor (ψ : Spinor) : Prop :=
  (∀ k, ContDiff ℝ ∞ (localSpinor ψ k)) ∧
    ∀ c z, z ≠ 0 → localSpinor ψ (true, c) z⁻¹ =
      spinTransition c z * localSpinor ψ (false, c) z

/-!
在边长 6 的正方形内做截断，再周期延拓。两图截断函数的平方和为 1，
因反演将 |z|²/(1+|z|²) 变为其补数。截断在 |z| ≥ 2 时为零。
6λ 是从球面面积换成单位环面测度时的平方根因子。
-/

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ
abbrev LocalL2 := Lp ℂ 2 (volume : Measure Torus)
abbrev Sections := PiLp 2 (fun _ : Patch => LocalL2)

def plane (t : Torus) : ℂ :=
  let x := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => -(1/2 : ℝ)) t).val
  6 * (x 0 : ℂ) + 6 * (x 1 : ℂ) * Complex.I

def densityCutoff (z : ℂ) : ℝ :=
  let r := ‖z‖ ^ 2
  let u := r / (1+r)
  let a := Real.smoothTransition (4/5 - u)
  let b := Real.smoothTransition (u - 1/5)
  12 / (1+r) * (a / Real.sqrt (a^2 + b^2))

def smoothData : Set Sections :=
  {u | ∃ ψ : Spinor, SmoothSpinor ψ ∧ ∀ k : Patch, ∀ᵐ t : Torus ∂volume,
    u k t = (densityCutoff (plane t) : ℂ) * localSpinor ψ k (plane t)}

/-- 将光滑旋量相对于圆球面积的 L² 完备化实现为四个局部分量空间中的闭子空间。 -/
def spinL2 : Submodule ℂ Sections := (Submodule.span ℂ smoothData).topologicalClosure

/-!
在正交标架中 Levi-Civita 联络形式为 2(y dx - x dy)/(1+|z|²)。
两个半旋量上的联络项是该形式乘以 ±i/2。用 t 作坐标并将协变导数
除以 2πi，普通弱导数的 Fourier 乘子即 nⱼ，联络项如下。
-/

def connectionCoeff (c : Bool) (j : Fin 2) (z : ℂ) : ℝ :=
  ((if c then -1 else 1) * 6 / (2 * Real.pi)) *
    ((if j = 0 then z.im else -z.re) / (1 + ‖z‖ ^ 2))

def potential (c : Bool) (j : Fin 2) : Lp ℂ ∞ (volume : Measure Torus) :=
  let f := fun t : Torus => (connectionCoeff c j (plane t) : ℂ)
  have hf : MemLp f ∞ (volume : Measure Torus) := by
    apply memLp_top_of_bound _ |((if c then -1 else 1 : ℝ) * 6 / (2 * Real.pi))|
    · filter_upwards with t
      let z := plane t
      have h : |if j = 0 then z.im else -z.re| ≤ ‖z‖ := by
        split
        · exact Complex.abs_im_le_norm _
        · rw [abs_neg]; exact Complex.abs_re_le_norm _
      have h' : |(if j = 0 then z.im else -z.re) / (1 + ‖z‖ ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (show 0 < 1 + ‖z‖ ^ 2 by positivity),
          div_le_one (by positivity)]
        nlinarith [sq_nonneg (‖z‖ - 1)]
      simp only [f, Complex.norm_real, Real.norm_eq_abs, connectionCoeff, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h'
    · have hp : Measurable plane := by
        unfold plane
        fun_prop
      unfold f connectionCoeff
      apply Measurable.aestronglyMeasurable
      split_ifs <;> fun_prop
  hf.toLp f

def connection (c : Bool) (j : Fin 2) : LocalL2 →L[ℂ] LocalL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (potential c j)

abbrev Coeffs := lp (fun _ : Mode => ℂ) 2
def fourier : LocalL2 ≃ₗᵢ[ℂ] Coeffs := UnitAddTorus.mFourierBasis.repr

abbrev GraphSpace := (↥spinL2) × (Fin 2 → Sections)

def localValue (k : Patch) : GraphSpace →L[ℂ] LocalL2 :=
  (PiLp.proj 2 (fun _ : Patch => LocalL2) k) ∘L spinL2.subtypeL ∘L
    (ContinuousLinearMap.fst ℂ _ _)

def ordinaryPart (k : Patch) (j : Fin 2) : GraphSpace →L[ℂ] LocalL2 :=
  ((PiLp.proj 2 (fun _ : Patch => LocalL2) k) ∘L (ContinuousLinearMap.proj j) ∘L
    (ContinuousLinearMap.snd ℂ _ _)) - (connection k.2 j) ∘L localValue k

def coeff (n : Mode) : LocalL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : Mode => ℂ) 2 n) ∘L fourier.toContinuousLinearEquiv.toContinuousLinearMap

/-- 采用局部弱导数定义 H¹。图中的第一项是 L² 旋量，第二项记录每个局部化分量
u = 6λχψ 的 (2πi)⁻¹∇ⱼu。核条件就是用所有 Fourier 单项式检验弱导数等式。
各截断的支集在图内紧，λ 和 1/λ 在其上有界。由乘积法则及 ∑ χ² = 1，
对这些局部化分量取图范数给出的正是 Levi-Civita Sobolev 拓扑。 -/
def spinH1 : Submodule ℂ GraphSpace :=
  ⨅ (k : Patch) (j : Fin 2) (n : Mode),
    LinearMap.ker (((coeff n) ∘L ordinaryPart k j -
      (n j : ℂ) • ((coeff n) ∘L localValue k)).toLinearMap)

def inclusion : (↥spinH1) →L[ℂ] (↥spinL2) :=
  (ContinuousLinearMap.fst ℂ _ _) ∘L spinH1.subtypeL

/-- 单位圆球上复旋量丛的 Rellich 紧嵌入。利用紧性只需有限张图，取 ℂP¹
的两张标准图使过渡函数显式化。证明不依赖 Kähler 恒等式或代数几何定理。 -/
theorem main : Function.Injective inclusion ∧ IsCompactOperator inclusion := by sorry

end
end OMA.S_mo_220082_c2
