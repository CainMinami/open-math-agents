-- corrects: mo-255706
import Mathlib

/-!
# Inverting conditional expectation with an observation filtration

Source: https://mathoverflow.net/questions/255706

The posted conditioning filtration F is X's own history, so at that endpoint
only X = Y almost surely at each time is possible. We retain this endpoint
and solve the inverse problem for every intermediate observation history H,
including G (Y's history) as the proposed nontrivial correction.
For fixed Y and H, take any integrable noise Z, subtract its prediction
given H and add Y. Keep precisely those strongly measurable versions X
whose raw history contains H. No particular SDE for Y was specified.
-/

namespace OMA.S_mo_255706_c2

open MeasureTheory

theorem main : ∀ {Ω ι E : Type} [m : MeasurableSpace Ω] [Preorder ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ι → Ω → E) (hx : ∀ t, StronglyMeasurable (X t))
    (hy : ∀ t, StronglyMeasurable (Y t)) (H : Filtration ι m),
    let F := Filtration.natural X hx
    let G := Filtration.natural Y hy
    (G ≤ H ∧ H ≤ F ∧ ∀ t, Integrable (X t) μ ∧ μ[X t | H t] =ᵐ[μ] Y t) ↔
      G ≤ H ∧ H ≤ F ∧ (∀ t, Integrable (Y t) μ) ∧
        ∃ Z : ι → Ω → E, (∀ t, Integrable (Z t) μ) ∧
          ∀ t, X t =ᵐ[μ] Y t + (Z t - μ[Z t | H t]) := by sorry

end OMA.S_mo_255706_c2
