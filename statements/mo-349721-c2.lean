-- corrects: mo-349721
import Mathlib

/-!
MathOverflow 349721. 在积分给出有界 L² 算子的前提下，给出满射的充要条件。
积分变量 s 与输出变量 x 都属于 (c,d)。要求公式对每个输入代表元成立，
以排除沿零测集取值导致的歧义。判据只涉及积分的近似误差和输入范数。
-/
namespace OMA.S_mo_349721_c2
open MeasureTheory Set

noncomputable def μ (c d : ℝ) : Measure ℝ := volume.restrict (Ioo c d)
noncomputable def ν (a b c d : ℝ) := (μ a b).prod (μ c d)

theorem main : ∀ (a b c d : ℝ), a < b → c < d →
    ∀ (p q : ℝ → ℝ) (α : ℝ → ℝ → ℝ),
    (∀ x ∈ Ioo c d, c ≤ q x ∧ q x ≤ p x ∧ p x ≤ d) →
    (∀ s ∈ Ioo c d, ∀ x ∈ Ioo c d, α s x ∈ Ioo a b) →
    ∀ T : Lp ℝ 2 (ν a b c d) →L[ℝ] Lp ℝ 2 (μ c d),
    (∀ (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (ν a b c d)),
      ∀ᵐ x ∂μ c d, IntervalIntegrable (fun s => f (α s x, s)) volume (q x) (p x) ∧
        T (hf.toLp f) x = ∫ s in q x..p x, f (α s x, s)) →
    (Function.Surjective T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Lp ℝ 2 (μ c d),
        ∃ (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (ν a b c d)) (z : Lp ℝ 2 (μ c d)),
          (∀ᵐ x ∂μ c d, z x = ∫ s in q x..p x, f (α s x, s)) ∧
          dist z g ≤ 1 / 2 * ‖g‖ ∧ ‖hf.toLp f‖ ≤ C * ‖g‖) := by sorry
end OMA.S_mo_349721_c2
