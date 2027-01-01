-- corrects: mo-155953
import Mathlib

namespace OMA.S_mo_155953_c2

open MeasureTheory ProbabilityTheory Filter

/-!
For every history event H on which the current state is i, the next state
has transition law K i and the holding time has law F i depending only on i.
The rectangle identity expresses their conditional independence given i.
Fin R numbers the states from zero. No moment or variance assumptions are imposed.
Source https://mathoverflow.net/questions/155953
-/
def IsMarkovRenewal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {R : ℕ}
    (X : ℕ → Ω → Fin R) (T : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (X n)) ∧ (∀ n, Measurable (T n)) ∧
  (∀ᵐ ω ∂P, T 0 ω = 0 ∧ Monotone (fun n => T n ω)) ∧
  ∃ (K : Fin R → ProbabilityMeasure (Fin R)) (F : Fin R → ProbabilityMeasure ℝ),
    ∀ (n : ℕ) (i : Fin R) (H : Set Ω),
      MeasurableSet[MeasurableSpace.comap
        (fun ω => fun k : Fin (n+1) => (X k.val ω, T k.val ω)) inferInstance] H →
      H ⊆ {ω | X n ω = i} →
      ∀ (A : Set (Fin R)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
        P (H ∩ {ω | X (n+1) ω ∈ A ∧ T (n+1) ω - T n ω ∈ B}) =
          P H * (K i : Measure (Fin R)) A * (F i : Measure ℝ) B

/-- Does every such process with finite first passage times satisfy the CLT? -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (R : ℕ), 0 < R → ∀ (X : ℕ → Ω → Fin R) (T : ℕ → Ω → ℝ),
      IsMarkovRenewal P X T →
      ∀ τ : ℝ → Ω → ℕ, (∀ m, Measurable (τ m)) →
      (∀ m, ∀ᵐ ω ∂P, IsLeast {n : ℕ | m < T n ω} (τ m ω)) →
      ∃ μ σ : ℝ, 0 < σ ∧
        TendstoInDistribution (fun (m : ℝ) ω => ((τ m ω : ℝ) - m * μ) / (Real.sqrt m * σ))
          atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  sorry

end OMA.S_mo_155953_c2
