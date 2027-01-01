-- corrects: mo-129506
import Mathlib

/-!
MathOverflow 129506. The exact integral tail is underdetermined even within
the subclass of constant coefficient diffusions. For constants b and c the
integrated SDE is exactly X(t) = X(0) + b (W(t) - W(0)) + c t.
Independence from the whole driving path permits the initial enlargement
of the Brownian filtration. U supplies independent uniform initial randomness.

The marginal formula holds at every level from a onwards, with a on the
decreasing branch. For every T > 1 the requested probabilities can differ
throughout [a,T*a). This concerns exact probabilities, not asymptotic equivalents.
-/
namespace OMA.S_mo_129506_c2
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

def Diffusion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (b c : ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  IsBrownianReal W P ∧ Measurable (X 0) ∧
  IndepFun (X 0) (fun ω t => W t ω) P ∧
  ∀ t : ℝ, 0 ≤ t → ∀ ω, X t ω = X 0 ω + b * (W t.toNNReal ω - W 0 ω) + c * t

noncomputable def integralTail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (X : ℝ → Ω → ℝ) (T x : ℝ) : ℝ :=
  P.real {ω | x < ∫ t in (0 : ℝ)..T, f (X t ω)}

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (U : Ω → Ioi (0 : ℝ)),
    IsBrownianReal W P → Measurable U → IndepFun U (fun ω t => W t ω) P →
    (∀ p ∈ Icc (0 : ℝ) 1, P.real {ω | (U ω : ℝ) < p} = p) →
    ∀ α a T : ℝ, 0 < α → Real.exp α⁻¹ ≤ a → a ^ (-α) * Real.log a < 1 → 1 < T →
    ∃ (b c : ℝ) (f : ℝ → ℝ) (X Y : ℝ → Ω → ℝ), Continuous f ∧
      Diffusion P W b c X ∧ Diffusion P W b c Y ∧
      (∀ t ∈ Icc 0 T, ∀ x ≥ a,
        P.real {ω | x < f (X t ω)} = x ^ (-α) * Real.log x ∧
        P.real {ω | x < f (Y t ω)} = x ^ (-α) * Real.log x) ∧
      ∀ x ∈ Ico a (T * a), integralTail P f X T x < integralTail P f Y T x := by sorry

end OMA.S_mo_129506_c2
