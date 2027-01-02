-- corrects: mo-422099
import Mathlib

namespace OMA.S_mo_422099_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-!
MathOverflow 422099, following Thomas Kojar's interval decomposition and Hölder
method. Use the linear small-scale cap of the cone covariance. The cumulative
mass retains the deterministic normalization of the question.
-/

noncomputable def covariance (ε δ r : ℝ) : ℝ :=
  if r ≤ ε then Real.log (δ / ε) + 1 - r / ε
  else Real.log (δ / min r δ)

noncomputable def cumulative {Ω : Type} (ε : ℝ) (X : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..x, Real.exp (X s ω - Real.log (1 / ε) / 2)

noncomputable def mass {Ω : Type} (F : ℝ → Ω → ℝ) (u v : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (F v ω - F u ω)

/-- On the cell [kh,kh+h), use an outer window for positive moments and
an inner window for negative moments. The cell probabilities involve only
cumulative masses at deterministic times. All moments are extended integrals. -/
theorem main :
    ∀ (ε δ : ℝ), 0 < ε → ε < δ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ → Ω → ℝ),
    IsGaussianProcess (fun s : Set.Ici (0 : ℝ) => X s) P →
    (∀ s : ℝ, 0 ≤ s → ∫ ω, X s ω ∂P = 0) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ ω, X s ω * X t ω ∂P = covariance ε δ |t - s|) →
    (∀ ω, ContinuousOn (fun s => X s ω) (Set.Ici 0)) →
    let F := cumulative ε X
    Measurable (Function.uncurry F) →
    (∀ ω, StrictMonoOn (fun x => F x ω) (Set.Ici 0)) →
    ∀ (a t h q p r : ℝ), 0 < a → 0 < h → h < t → p.HolderConjugate r →
    ∀ T : Ω → ℝ, Measurable T → (∀ᵐ ω ∂P, 0 ≤ T ω ∧ F (T ω) ω = a) →
    (∫⁻ ω, mass F (T ω) (T ω + t) ω ^ q ∂P) ≤
      ∑' k : ℕ, let u := (k : ℝ) * h
                let W := if 0 ≤ q then mass F u (u + h + t) else mass F (u + h) (u + t)
                (∫⁻ ω, W ω ^ (q * p) ∂P) ^ (1 / p) *
                  P {ω | F u ω ≤ a ∧ a < F (u + h) ω} ^ (1 / r) := by sorry

end OMA.S_mo_422099_c2
