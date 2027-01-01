-- corrects: mo-184882
import Mathlib

/-!
MathOverflow 184882，取 0 < ε ≤ 1。采用 Escauriaza、Kenig、Ponce 和 Vega 的
Hardy's uncertainty principle, convexity and Schrödinger evolutions 第 4 节
公式 (4.1) 定义 mild solution，按 (4.5) 对解施加热半群。

用闭二次型的谱表示指定 H = Δ + V₁。正算子 (1+M)I - H 在 H¹ 上的二次型为
‖f‖² + ‖∇f‖² + ∫ (M-V₁)|f|²。下方 form 要求扩展值等式对所有 L² 元素成立，
从而也指定了型域。谱空间取带任意 σ-有限 Borel 测度的 ℝ，谱值 k(y) 与坐标 y
分开，允许谱重数和原子。wave 与 heat 分别是 exp(itH) 与 exp(sH) 的谱乘子。
-/

open MeasureTheory Set FourierTransform
open scoped ENNReal
namespace OMA.S_mo_184882_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev State (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

/-- 按 Plancherel 公式定义扩展值 H¹ 范数的平方。 -/
noncomputable def h1sq {n : ℕ} (f : State n) : ℝ≥0∞ :=
  ∫⁻ ξ : Space n, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖(𝓕 f) ξ‖ ^ 2)

structure Flow {n : ℕ} (V₁ : Space n → ℝ) (M : ℝ) (μ : Measure ℝ) where
  U : State n ≃ₗᵢ[ℂ] Lp ℂ 2 μ
  k : ℝ → ℝ
  measurable_k : Measurable k
  lower : ∀ y, 1 ≤ k y
  form : ∀ f : State n, h1sq f +
    (∫⁻ x : Space n, ENNReal.ofReal ((M - V₁ x) * ‖f x‖ ^ 2)) =
    ∫⁻ y, ENNReal.ofReal (k y * ‖U f y‖ ^ 2) ∂μ
  wave : ℝ → State n ≃ₗᵢ[ℂ] State n
  wave_spec : ∀ t f, ∀ᵐ y ∂μ, U (wave t f) y =
    Complex.exp (((t * (1 + M - k y) : ℝ) : ℂ) * Complex.I) * U f y
  heat : ℝ → State n →L[ℂ] State n
  heat_spec : ∀ s ≥ 0, ∀ f, ∀ᵐ y ∂μ, U (heat s f) y =
    (Real.exp (s * (1 + M - k y)) : ℂ) * U f y

/-- 原帖文字对 V₂ 加权，显示公式对总势 V 加权。下方 main 包含两种读法。 -/
def GaussianBound {n : ℕ} (W : ℝ → Space n → ℂ) (α β K : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x : Space n,
    Real.exp (‖x‖ ^ 2 / (α * t + β)) * ‖W t x‖ ≤ K

/-- F t 表示 V₂(t)u(t) 的空间 L² 等价类。 -/
def Mild {n : ℕ} {V₁ : Space n → ℝ} {M : ℝ} {μ : Measure ℝ}
    (H : Flow V₁ M μ) (V₂ : ℝ → Space n → ℂ)
    (u₀ : State n) (u F : ℝ → State n) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ u 0 = u₀ ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x : Space n, F t x = V₂ t x * u t x) ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    IntervalIntegrable (fun s => H.wave (t - s) (Complex.I • F s)) volume 0 t ∧
    u t = H.wave t u₀ + ∫ s in (0 : ℝ)..t, H.wave (t - s) (Complex.I • F s)

theorem main : ∀ (n : ℕ) (_ : 0 < n) (V₁ : Space n → ℝ) (V₂ : ℝ → Space n → ℂ)
    (M α β K : ℝ), 0 ≤ M → 0 < α → 0 < β → 0 ≤ K →
    Measurable V₁ → Measurable (Function.uncurry V₂) →
    (∀ᵐ x, |V₁ x| ≤ M) →
    (GaussianBound V₂ α β K ∨ GaussianBound (fun t x => V₁ x + V₂ t x) α β K) →
    ∀ (μ : Measure ℝ) [SigmaFinite μ] (H : Flow V₁ M μ)
      (u₀ : State n) (u F : ℝ → State n), Mild H V₂ u₀ u F →
    ∀ ε ∈ Ioc (0 : ℝ) 1,
      MemLp (fun t => H.heat (ε * t) (u t)) ∞ (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∫⁻ t in Icc (0 : ℝ) 1, h1sq (H.heat (ε * t) (u t))) < ∞ := by sorry

end OMA.S_mo_184882_c2
