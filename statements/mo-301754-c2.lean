-- corrects: mo-301754
import Mathlib

/-!
MathOverflow 301754, https://mathoverflow.net/questions/301754

We test the proposed general existence assertion on smooth bounded domains
in dimension one, i.e. bounded open intervals. A disproof in this dimension
suffices. As in the question, f and g are smooth on the open domain, with
no extension to its closure stipulated. We include smoothness of φ as
clarified by the author in the comments.

We use the absolutely continuous representatives of one-dimensional
Sobolev functions. The first integral identity expresses u ∈ W¹,¹ with
derivative v and the endpoint conditions impose zero trace. The second
expresses v ∈ W¹,¹_loc with weak derivative -w, so w = -Δu. This allows
even locally integrable second derivatives, and includes H² solutions.
-/

namespace OMA.S_mo_301754_c2

open Set MeasureTheory
open scoped ContDiff

def DirichletSolution (a b : ℝ) (f g φ u : ℝ → ℝ) : Prop :=
  u a = 0 ∧ u b = 0 ∧ ∃ v w : ℝ → ℝ,
    IntegrableOn v (Ioo a b) ∧
    (∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, v t) ∧
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y →
      IntervalIntegrable w volume x y ∧ v x - v y = ∫ t in x..y, w t) ∧
    (∀ᵐ x ∂volume.restrict (Ioo a b),
      w x + max 0 (g x + w x) * φ (u x) = f x)

theorem main : ∀ (a b : ℝ), a < b → ∀ (f g φ : ℝ → ℝ),
    ContDiffOn ℝ ∞ f (Ioo a b) → ContDiffOn ℝ ∞ g (Ioo a b) →
    ContDiff ℝ ∞ φ → (∃ M : ℝ, ∀ s, 0 ≤ φ s ∧ φ s ≤ M) →
    ∃ u, DirichletSolution a b f g φ u := by sorry

end OMA.S_mo_301754_c2
