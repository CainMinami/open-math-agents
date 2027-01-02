-- corrects: mo-232727
import Mathlib

/-!
https://mathoverflow.net/questions/232727
For each given Brownian driver, ask whether every continuous strong solution
admits the proposed reduction, even allowing the functions to depend on the
solution. No restriction on initial values is imposed in the question.
Time is real, with only nonnegative times used. For continuous adapted
integrands the Itô integral is the probability limit of left endpoint sums.
We exhibit a counterexample with X identically zero. Thus even for
merely measurable f and g the candidate integrands are continuous.
-/
namespace OMA.S_mo_232727_c2
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type} [MeasurableSpace Ω]

def StrongPath (B : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Ici 0)) ∧
  ∀ t : ℝ, 0 ≤ t → Measurable[⨆ s : Set.Iic t.toNNReal,
    MeasurableSpace.comap (B s.val) inferInstance] (X t)

noncomputable def grid (t : ℝ) (n i : ℕ) : ℝ := t * i / (n + 1 : ℝ)

def ItoEq (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (Z a b : ℝ → Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    TendstoInMeasure P (fun (n : ℕ) ω =>
      ∑ i ∈ Finset.range (n+1), b (grid t n i) ω *
        (B (grid t n (i+1)).toNNReal ω - B (grid t n i).toNNReal ω))
      atTop (fun ω => Z t ω - Z 0 ω - ∫ s in (0 : ℝ)..t, a s ω)

def Coupled (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (X Y : ℝ → Ω → ℝ) : Prop :=
  StrongPath B X P ∧ StrongPath B Y P ∧
  ItoEq P B X (fun t ω => -Y t ω * X t ω) (fun t ω => X t ω ^ 2) ∧
  ItoEq P B Y (fun t ω => -2 * Y t ω ^ 2) (fun t ω => 2 * X t ω * Y t ω)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∃ X Y, X = (fun _ _ => 0) ∧ Coupled P B X Y ∧
      ¬ ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      ItoEq P B Y (fun t ω => f (X t ω)) (fun t ω => g (X t ω)) := by sorry

end OMA.S_mo_232727_c2
