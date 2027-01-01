-- corrects: mo-401977
import Mathlib

open scoped ContDiff
open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_401977_c2

/-!
MathOverflow 401977, “What are the local degrees of freedom in the space of
smooth functions?” https://mathoverflow.net/questions/401977

Two obstructions to independent steering. Even on just the positive side
of an anchor, arbitrary simultaneous choices in nontrivial data spaces
cannot all be realized. This includes local observations, even without
requiring locality or uniqueness. It does not exclude compatibility
conditions such as continuity in the finite-order analogy.

For compatible data we also prove uniqueness on the half-line given the
initial right germ and each subsequent right germ modulo analytic germs.

For the random walk question, equality of the joint laws with the full
jet expresses equality in distribution conditional on that jet. This
necessary part of conditional i.i.d. already forces affine paths.
-/

noncomputable def jet (f : ℝ → ℝ) (x : ℝ) : ℕ → ℝ := fun n => iteratedDeriv n f x

theorem main :
    (∀ (a : ℝ) (j : ℕ → ℝ) (D : Set.Ioi a → Type) [∀ x, Nontrivial (D x)]
      (observe : {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ jet f a = j} → ∀ x, D x),
      ¬ Function.Surjective observe) ∧
    (∀ (a : ℝ) (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      f =ᶠ[𝓝[≥] a] g →
      (∀ x > a, ∃ u : ℝ → ℝ, AnalyticAt ℝ u x ∧ (f - g) =ᶠ[𝓝[≥] x] u) →
      Set.EqOn f g (Set.Ici a)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Ω → ℝ → ℝ), (∀ᵐ w ∂μ, ContDiff ℝ ∞ (F w)) →
      (∀ x h : ℝ, 0 < h →
        IdentDistrib (fun w => (jet (F w) x, F w (x + h) - F w x))
          (fun w => (jet (F w) x, F w x - F w (x - h))) μ μ) →
      ∀ᵐ w ∂μ, ∃ b m : ℝ, ∀ x : ℝ, F w x = b + m * x) := by
  sorry

end OMA.S_mo_401977_c2
