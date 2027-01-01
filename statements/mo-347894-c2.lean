-- corrects: mo-347894
import Mathlib

/-!
MathOverflow 347894. We use signed bounded mean-zero functions, since a
nonnegative mean-zero function vanishes almost everywhere. We require both
optimization domains to be nonempty. A sufficient dependence condition is
upper semicontinuity and quasiconcavity of each fixed-test energy on W,
expressed by closed convex upper level sets in the ambient Hilbert space.
The conclusion concerns attainment of the max-inf, without interchanging extrema.
-/

namespace OMA.S_mo_347894_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def energy {E : Type} [MeasurableSpace E] (μ : Measure E)
    (κ : Kernel E E) (g : Lp ℝ 2 μ) : ℝ :=
  ∫ x, (∫ y, |g x - g y| ^ 2 ∂(κ x)) ∂μ

def tests {E : Type} [MeasurableSpace E] (μ : Measure E) : Set (Lp ℝ 2 μ) :=
  {g | g ≠ 0 ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C) ∧ (∫ x, g x ∂μ) = 0}

theorem main :
    ∀ {E H : Type} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (base : Measure E) (p : E → ℝ≥0∞) (_ : Measurable p)
      [IsProbabilityMeasure (base.withDensity p)]
      (W : Set H) (_ : W.Nonempty) (_ : IsClosed W) (_ : Convex ℝ W)
      (_ : interior W = ∅) (_ : ∀ w ∈ W, ‖w‖ ≤ 1) (κ : W → Kernel E E)
      (_ : ∀ w x, κ w x Set.univ ≤ 1)
      (_ : ∀ w, Measure.map Prod.swap ((base.withDensity p).compProd (κ w)) =
        (base.withDensity p).compProd (κ w)),
    let μ := base.withDensity p
    (tests μ).Nonempty →
    (∀ (g : tests μ) (t : ℝ),
      let S := Subtype.val '' {w : W | t ≤ energy μ (κ w) g.val}
      IsClosed S ∧ Convex ℝ S) →
    ∃ w₀ : W, ∀ w : W,
      (⨅ g : tests μ, energy μ (κ w) g.val / ‖g.val‖ ^ 2) ≤
      (⨅ g : tests μ, energy μ (κ w₀) g.val / ‖g.val‖ ^ 2) := by
  sorry

end OMA.S_mo_347894_c2
