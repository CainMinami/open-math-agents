-- corrects: mo-98753
import Mathlib

/-!
# First-order periodic averaging on the slow time scale
MathOverflow 98753. See also J. A. Sanders, "Averaging", Scholarpedia,
the section on periodic averaging. We assume C¹ regularity of the
oscillatory primitive along the slow profile.
-/

namespace OMA.S_mo_98753_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def meanField (P : ℝ) (F : ℝ → E → E) (x : E) : E :=
  P⁻¹ • ∫ r in (0 : ℝ)..P, F r x

/-- Integrating the centered forcing removes the secular term. -/
noncomputable def corrector (P : ℝ) (F : ℝ → E → E) (y : ℝ → E) (p : ℝ × ℝ) : E :=
  ∫ r in (0 : ℝ)..p.1, F r (y p.2) - meanField P F (y p.2)

/-- Uniform accuracy of the averaged solution for every exact trajectory
with matching initial data. The error constant is independent of ε. -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (P T : ℝ) (L : NNReal) (F : ℝ → X → X) (y : ℝ → X),
      0 < P → 0 < T → 0 < L →
      (∀ x, Continuous (fun t => F t x)) →
      (∀ x, Function.Periodic (fun t => F t x) P) →
      (∀ t, LipschitzWith L (F t)) →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt y (meanField P F (y s)) s) →
      ContDiff ℝ 1 (corrector P F y) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : ℝ → X,
        u 0 = y 0 →
        ContinuousOn u (Set.Icc 0 (T / ε)) →
        (∀ t ∈ Set.Ico 0 (T / ε),
          HasDerivWithinAt u (ε • F t (u t)) (Set.Ici t) t) →
        ∀ t ∈ Set.Icc 0 (T / ε), ‖u t - y (ε * t)‖ ≤ C * ε := by
  sorry

end OMA.S_mo_98753_c2
