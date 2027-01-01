-- corrects: mo-460604
import Mathlib

/-!
# 自归一化重对数律

原题 https://mathoverflow.net/questions/460604 （green1052）。

`X i` 表示第 `i+1` 项，故每一项的界均使用含该项的前 `i+1` 项和。
这里逐项采用原帖显示的常数为 1 的界，保留其与经典 little-o 条件的区别。
使用 Lean 的全定义实函数，并在扩展实数中取上极限。
-/

namespace OMA.S_mo_460604_c2

open MeasureTheory ProbabilityTheory Filter

noncomputable def S {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, X k

noncomputable def V {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (X k ω) ^ 2

noncomputable def s2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (S X n ω) ^ 2 ∂μ

noncomputable def M {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (s2 μ X n) / Real.sqrt (Real.log (Real.log (s2 μ X n)))

noncomputable def R {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  S X n ω / Real.sqrt (2 * V X n ω * Real.log (Real.log (V X n ω)))

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, Integrable (X i) μ ∧ ∫ ω, X i ω ∂μ = 0) →
      (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) →
      Tendsto (fun n => Real.sqrt (s2 μ X n)) atTop atTop →
      (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M μ X (i + 1)) →
      ∀ᵐ ω ∂μ, limsup (fun n => (R X n ω : EReal)) atTop = 1 := by
  sorry

end OMA.S_mo_460604_c2
