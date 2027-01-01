-- corrects: mo-313839
import Mathlib

/-!
# Floquet 随机过程
https://mathoverflow.net/questions/313839

取连续周期线性漂移，稳定性用 Floquet 单周期算子的某个正整数次幂严格收缩来表述。
对有限维系统，这对应于所有 Floquet 乘子模小于一。
在带有向后一个周期的保测平移 σ 的 Brownian 空间上工作（例如双边 Wiener 空间）。
只用非负时间。平移条件只涉及噪声和滤过。对加性噪声，SDE 的路径形式是
X - W 连续且在正时间的导数为 A(t) X(t)，这等价于积分形式。

从给定的适应解出发，要求初值可积。构造同一噪声驱动的适应解 Y，
其所有有限维分布都具有周期 T。证明 X 沿各相位的有限维分布弱收敛到 Y 的分布，
并给出 X 与 Y 几乎处处的指数耦合估计。
-/

namespace OMA.S_mo_313839_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

abbrev State (n : ℕ) := Fin n → ℝ

def Solves {n : ℕ} (A : ℝ → State n →L[ℝ] State n) (w x : ℝ → State n) : Prop :=
  ContinuousOn (fun t => x t - w t) (Ici 0) ∧
  ∀ t : ℝ, 0 < t → HasDerivAt (fun s => x s - w s) (A t (x t)) t

def FloquetStable {n : ℕ} (A : ℝ → State n →L[ℝ] State n) (T a : ℝ) : Prop :=
  ∃ p : ℕ, 0 < p ∧
  ∀ z : ℝ → State n, ContinuousOn z (Ici 0) →
    (∀ t : ℝ, 0 < t → HasDerivAt z (A t (z t)) t) →
    ‖z (p * T)‖ ≤ Real.exp (-a * (p * T)) * ‖z 0‖

def Brownian {n : ℕ} {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ m) (W : ℝ → Ω → State n) : Prop :=
  (∀ i, IsBrownianReal (fun t : ℝ≥0 => fun ω => W t ω i) P) ∧
  iIndepFun (fun i ω (t : ℝ≥0) => W t ω i) P ∧
  (∀ t, 0 ≤ t → Measurable[ℱ t] (W t)) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Indep (ℱ s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P

theorem main :
    ∀ (n : ℕ) (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ m) (W X : ℝ → Ω → State n)
      (A : ℝ → State n →L[ℝ] State n) (T a : ℝ) (σ : Ω → Ω),
    0 < T → 0 < a → Continuous A → Function.Periodic A T → FloquetStable A T a →
    Brownian P ℱ W → MeasurePreserving σ P P →
    (∀ t, 0 ≤ t → Measurable[ℱ t, ℱ (t + T)] σ) →
    (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → W (t + T) (σ ω) - W T (σ ω) = W t ω) →
    (∀ t, 0 ≤ t → Measurable[ℱ t] (X t)) →
    Integrable (X 0) P →
    (∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => X t ω)) →
    ∃ Y : ℝ → Ω → State n,
      (∀ t, 0 ≤ t → Measurable[ℱ t] (Y t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t => Y t ω) (Ici 0) ∧
        Solves A (fun t => W t ω) (fun t => Y t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → Y (t + T) (σ ω) = Y t ω) ∧
      (∀ (d : ℕ) (u : Fin d → ℝ), (∀ i, 0 ≤ u i) →
        P.map (fun ω i => Y (u i + T) ω) = P.map (fun ω i => Y (u i) ω)) ∧
      (∀ (d : ℕ) (u : Fin d → ℝ), (∀ i, 0 ≤ u i) →
        ∀ φ : (Fin d → State n) → ℝ, Continuous φ → (∃ B, ∀ v, ‖φ v‖ ≤ B) →
          Tendsto (fun k : ℕ => ∫ ω, φ (fun i => X (u i + k * T) ω) ∂P)
            atTop (𝓝 (∫ ω, φ (fun i => Y (u i) ω) ∂P))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
        ‖X t ω - Y t ω‖ ≤ C * Real.exp (-a * t) * ‖X 0 ω - Y 0 ω‖) := by sorry

end OMA.S_mo_313839_c2
