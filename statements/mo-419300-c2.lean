-- corrects: mo-419300
import Mathlib

/-! # Gradient bounds on a solution of a linear elliptic problem
https://mathoverflow.net/questions/419300

Radial test of the proposed estimate on balls centered at the origin. For
φ(x)=u(|x|), the radial Hessian eigenvalue is w=u'', the N-1 tangential
eigenvalues are v/r (v=u'), and the gradient length is |v|. Thus the
following is necessary for the proposed estimate. We impose continuity
through the center and classical regularity off it, where the PDE is defined.

What was corrected (issue #352273, recorded report #201869): the
question poses the equation on a domain Ω that contains the origin, so a solution is regular at the
centre, and the estimate concerns sup_Ω |∇φ|. The original edition assumed only continuity of u on
[0, R], which admits solutions singular at the origin (u = 1 - √r, f = 0, with |u'| unbounded), and
the merged disproof rests on such a solution. This edition adds the one hypothesis that the radial
derivative v = u' (the gradient length) is continuous up to the centre, `ContinuousOn v (Set.Ico 0 R)`.
Nothing else is changed.
-/
namespace OMA.S_mo_419300_c2

theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ R : ℝ, 0 < R → ∀ γ : ℝ, 0 < 1 + γ →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u v w f : ℝ → ℝ, ContinuousOn u (Set.Icc 0 R) → u R = 0 →
    ContinuousOn w (Set.Ioo 0 R) →
    ContinuousOn v (Set.Ico 0 R) →
    (∀ r ∈ Set.Ioo 0 R, HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
      (1 + γ) * w r + ((N : ℝ) - 1) * v r / r = f r) →
    ∀ M : ℝ, 0 ≤ M → (∀ r ∈ Set.Icc 0 R, |f r| ≤ M) →
    ∀ r ∈ Set.Ioo 0 R, |v r| ≤ C * M := by sorry
end OMA.S_mo_419300_c2
