-- corrects: mo-446746
import Mathlib

/-!
MathOverflow 446746，Simon Kuang。原帖的两个问题是开放式的。
这里给出两个充分条件定理。参数空间可以取欧氏空间的子集。
有限样本部分用逐点逼近的有限网格，允许损失有右连续跳跃。
统计部分用局部可积下界代替 Lipschitz 条件，给出近似 M 估计的强一致性。
两部分均不要求损失有界。正半轴上的单调性已蕴含局部可积性。
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
namespace OMA.S_mo_446746_c2

noncomputable def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i

noncomputable def fit {T : Type} (n : ℕ) (e : ℕ → T → ℝ) (L : ℝ → ℝ) (t : T) :=
  avg n (fun i => L (e i t))

noncomputable def risk {Ω Z T : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Z) (e : Z → T → ℝ) (L : ℝ → ℝ) (t : T) :=
  ∫ w, L (e (X 0 w) t) ∂P

theorem main : ∀ (L : ℝ → ℝ), MonotoneOn L (Ioi 0) →
    (∀ {T : Type} [MetricSpace T] (n : ℕ), 0 < n →
      ∀ (e : ℕ → T → ℝ), (∀ i < n, Continuous (e i)) →
      (∀ i < n, ∀ t, 0 < e i t) →
      (∀ x > 0, ContinuousWithinAt L (Ici x) x) →
      ∀ (G : ℕ → Finset T), (∀ k, (G k).Nonempty) →
      (∀ t, ∃ g : ℕ → T, (∀ k, g k ∈ G k) ∧ Tendsto g atTop (𝓝 t)) →
      ∃ u : ℕ → T, (∀ k, u k ∈ G k ∧ ∀ v ∈ G k, fit n e L (u k) ≤ fit n e L v) ∧
        ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, fit n e L (u k) < fit n e L t + ε) ∧
    (∀ {Ω Z T : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
      [MetricSpace T] [CompactSpace T] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Z), (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
      (∀ i, IdentDistrib (X i) (X 0) P P) →
      ∀ (e : Z → T → ℝ), (∀ t, Measurable (fun z => e z t)) →
      (∀ t, ∀ δ : ℝ, 0 < δ → ∀ᶠ v in 𝓝 t, ∀ z, |e z v - e z t| < δ) →
      ContinuousOn L (Ioi 0) →
      (∀ t, Integrable (fun w => L (e (X 0 w) t)) P) →
      ∀ (m : Z → ℝ), Measurable m → (∀ z t, 0 < m z ∧ m z ≤ e z t) →
      Integrable (fun w => L (m (X 0 w))) P →
      ∀ t₀, (∀ t, t ≠ t₀ → risk P X e L t₀ < risk P X e L t) →
      ∀ᵐ w ∂P, ∀ (u : ℕ → T) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ t, fit n (fun i => e (X i w)) L (u n) ≤
          fit n (fun i => e (X i w)) L t + η n) →
        Tendsto u atTop (𝓝 t₀)) := by sorry

end OMA.S_mo_446746_c2
