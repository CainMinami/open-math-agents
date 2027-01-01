-- corrects: mo-132443
import Mathlib

/-!
MathOverflow 132443. Does the stated density LP always have a maximizer
when feasible? It suffices to test this guarantee on the full simplex in
ℝ², parametrized bijectively by x ↦ (x, 1 - x) for 0 ≤ x ≤ 1.
Normalized affine volume is dx in this coordinate. Functions are extended
off the interval with no constraints there. As its volume is one, integrating
the outgoing term (constant in x) gives the density at y itself.
Balance is required for every y, as in the question. All displayed integrals
must exist. We use the nonnegative convention for densities.
-/

namespace OMA.S_mo_132443_c2

open MeasureTheory Set

noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)

variable {A : Type} [Fintype A]

def feasible (p : A → ℝ → ℝ → ℝ) (π : A → ℝ → ℝ) : Prop :=
  (∀ a, Integrable (π a) μ) ∧
  (∀ a x, x ∈ Icc (0 : ℝ) 1 → 0 ≤ π a x) ∧
  (∫ x, ∑ a, π a x ∂μ) = 1 ∧
  ∀ y ∈ Icc (0 : ℝ) 1,
    Integrable (fun x => ∑ a, p a x y * π a x) μ ∧
    (∑ a, π a y) = ∫ x, ∑ a, p a x y * π a x ∂μ

noncomputable def reward (r π : A → ℝ → ℝ) : ℝ :=
  ∫ x, ∑ a, r a x * π a x ∂μ

theorem main :
    ∀ (A : Type) [Fintype A] [Nonempty A] (l u : ℝ)
      (r : A → ℝ → ℝ) (p : A → ℝ → ℝ → ℝ),
      (∀ a, Measurable (r a) ∧ ∀ x ∈ Icc (0 : ℝ) 1, r a x ∈ Icc l u) →
      (∀ a, Measurable (Function.uncurry (p a)) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p a x y) ∧
          Integrable (p a x) μ ∧ (∫ y, p a x y ∂μ) = 1) →
      (∃ π, feasible p π) →
      ∃ π, feasible p π ∧ ∀ ρ, feasible p ρ → reward r ρ ≤ reward r π := by
  sorry

end OMA.S_mo_132443_c2
