-- corrects: mo-396068
import Mathlib

/-!
# Rademacher 级数族几乎处处有上界的有限计数判据

原题 https://mathoverflow.net/questions/396068

每列按自然顺序取部分和，以允许条件收敛。对前 k 列、前 n 行，枚举全部
2^n 种公共符号向量，计算至少一列超过 C 的比例。判据要求对每个正误差，
能选取与 k 无关的 C，使每个固定的 k 在 n 充分大时该比例不超过误差。
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_396068_c2

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def badSigns (a : ℕ → ℕ → ℝ) (C k n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun σ => ∃ j < k, (C : ℝ) < ∑ i : Fin n, a i j * sign (σ i)

def finiteTest (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
    ((badSigns a C k n).card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n ≤ ε

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Bool) (a : ℕ → ℕ → ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i b, μ {ω | X i ω = b} = (2⁻¹ : ℝ≥0∞)) →
    (∀ j, Summable (fun i => (a i j) ^ 2)) →
    ((∀ᵐ ω ∂μ, ∃ Z : ℕ → ℝ, (∀ j, Tendsto
      (fun n => ∑ i ∈ Finset.range n, a i j * sign (X i ω)) atTop (𝓝 (Z j))) ∧
      BddAbove (Set.range Z)) ↔ finiteTest a) := by sorry

end OMA.S_mo_396068_c2
