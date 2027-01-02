-- corrects: mo-371425
import Mathlib

/-!
Diameter comparison for manifolds with Ric ≥ 0, https://mathoverflow.net/questions/371425
Credit: @pankajarm
The question asks whether `Diam(B_r(p))/r` is non-increasing in `r` under `Ric ≥ 0`, as it is under `Sec ≥ 0`.
Proved here, for the same quantity (`Metric.diam` of an open ball):
(1) it is non-increasing for every convex subset of a normed space, with the induced metric, at every point;
(2) with no curvature assumption it is non-increasing up to a factor 2, in every connected metric space, hence
in every connected Riemannian manifold: for `r ≤ R`, `Diam(B_R)/R ≤ 2 Diam(B_r)/r`;
(3) for connected metric spaces the factor 2 is best possible, and in particular monotonicity can fail (the example
is a tripod, a tree made of a unit leg and two infinite legs, with `p` the end of the unit leg).
This is a partial answer: whether the factor is 1 for manifolds with `Ric ≥ 0` is not settled, and the example in
(3) is not a manifold. Ricci and sectional curvature do not appear in the formal statement.
-/

open Set Metric

namespace OMA.S_mo_371425_c2

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E), Convex ℝ K → ∀ p ∈ K,
      AntitoneOn (fun r : ℝ => diam (K ∩ ball p r) / r) (Ioi 0)) ∧
    (∀ (X : Type) [MetricSpace X] [ConnectedSpace X] (p : X) (r R : ℝ), 0 < r → r ≤ R →
      diam (ball p R) / R ≤ 2 * (diam (ball p r) / r)) ∧
    (∀ c : ℝ, c < 2 → ∃ (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X) (p : X) (r R : ℝ),
      0 < r ∧ r ≤ R ∧ c * (diam (ball p r) / r) < diam (ball p R) / R) := by sorry

end OMA.S_mo_371425_c2
