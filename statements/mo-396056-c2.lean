-- corrects: mo-396056
import Mathlib

/-!
Regularity of the distance function to a compact set in an Alexandrov space,
https://mathoverflow.net/questions/396056
Credit: @pankajarm

In `X = ℝ` (a 1-dimensional Alexandrov space of curvature `≥ 0`) the directions at `x` are
`±1`; `x ∉ K` is critical for `f = dist(·, K)` when its right derivative is `≤ 0` and its left
derivative is `≥ 0` (no direction with positive directional derivative). For the compact
`K = {0} ∪ {2⁻ⁿ}` the midpoints of the gaps are critical, at arbitrarily small distances from `K`, so for no
`ε > 0` is `f` free of critical points on `B_ε(K) \ K`; this is the Cantor-set idea of the
comment by Logan Fox, in dimension one. This is a partial answer: it refutes the collar reading;
the literal reading with `ε₁` close to `ε` is not covered (in `ℝ` that reading holds).
-/

namespace OMA.S_mo_396056_c2

/-- The compact set `{0} ∪ {2⁻ⁿ : n ∈ ℕ}`. -/
def K : Set ℝ := insert 0 (Set.range fun n : ℕ => (1 / 2 : ℝ) ^ n)

/-- `x` is a critical point of `dist(·, S)` on `ℝ`: `x ∉ S`, the one-sided derivatives exist,
and the directional derivatives in both directions `+1` and `-1` are `≤ 0`. -/
def IsCritical (S : Set ℝ) (x : ℝ) : Prop :=
  x ∉ S ∧ ∃ a b : ℝ,
    HasDerivWithinAt (fun y => Metric.infDist y S) a (Set.Ici x) x ∧
    HasDerivWithinAt (fun y => Metric.infDist y S) b (Set.Iic x) x ∧ a ≤ 0 ∧ 0 ≤ b

theorem main :
    IsCompact K ∧
    ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, IsCritical K x ∧ 0 < Metric.infDist x K ∧
      Metric.infDist x K < ε := by sorry

end OMA.S_mo_396056_c2
