-- corrects: mo-238894
import Mathlib

/-!
For a stationary ergodic reference law P, the sample law Q can be P itself
or any absolutely continuous change of path law (in particular a change of
initial density). No ergodicity of an arbitrary Markov model is presumed.
Windows are indexed by their starting time, so the first complete window
ends at L. The transition density is for the fixed parameter in the question.
-/
namespace OMA.S_mo_238894_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {E : Type} [MeasurableSpace E]

def shift (x : ℕ → E) (i : ℕ) := x (i + 1)

def window (L : ℕ) (x : ℕ → E) (i : Fin (L + 1)) := x i.val

/-- Restricting to any observed history event, the current and next states
still have joint law given by the restricted current marginal and K. -/
def MarkovLaw (P : Measure (ℕ → E)) (K : Kernel E E) : Prop :=
  ∀ (n : ℕ) (A : Set (Fin (n + 1) → E)), MeasurableSet A →
    let R := P.restrict (window n ⁻¹' A)
    R.map (fun x => (x n, x (n + 1))) = (R.map (fun x => x n)) ⊗ₘ K

theorem main : ∀ (E : Type) [MeasurableSpace E]
    (P Q : Measure (ℕ → E)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    Ergodic shift P → Q ≪ P →
    (∀ (L : ℕ) (f : (Fin (L + 1) → E) → ℝ), Measurable f →
      Integrable (fun x => f (window L x)) P →
      ∀ᵐ x ∂Q, Tendsto (fun N : ℕ =>
        (∑ t ∈ Finset.range N, f (fun i => x (i.val + t))) / (N : ℝ))
        atTop (𝓝 (∫ x, f (window L x) ∂P))) ∧
    (∀ (ν : Measure E) [SFinite ν] (p : E → E → ℝ), Measurable (Function.uncurry p) →
      (∀ a b, 0 ≤ p a b) →
      let K := (Kernel.const E ν).withDensity (fun a b => ENNReal.ofReal (p a b))
      IsMarkovKernel K → MarkovLaw P K → MarkovLaw Q K →
      (∀ᵐ x ∂P, 0 < p (x 0) (x 1)) →
      Integrable (fun x => Real.log (p (x 0) (x 1))) P →
      ∀ᵐ x ∂Q, Tendsto (fun N : ℕ =>
        (∑ t ∈ Finset.range N, Real.log (p (x t) (x (t + 1)))) / (N : ℝ))
        atTop (𝓝 (∫ z, Real.log (p z.1 z.2) ∂((P.map (fun x => x 0)) ⊗ₘ K)))) := by
  sorry

end OMA.S_mo_238894_c2
