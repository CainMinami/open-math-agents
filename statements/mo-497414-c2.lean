-- corrects: mo-497414
import Mathlib

/-!
Electric potential for configurations in the sphere, https://mathoverflow.net/questions/497414
Credit: @pankajarm
Configurations of `k` distinct points of the unit sphere `Sⁿ` in `ℝⁿ⁺¹`, with energy `∑_{i<j} 1 / |p_i - p_j|`. A
configuration is called critical when, for each `i`, the derivative of the energy vanishes as `p_i` moves along any unit
speed great circle through `p_i` with the other points fixed (these directions span the tangent space of `(Sⁿ)^k`).
Proved, for every `n`: for `k = 2` the critical configurations are exactly the antipodal pairs, and for `k = 3` exactly
those with `p_0 + p_1 + p_2 = 0`, i.e. the equilateral triangles on great circles. The question states both without proof.
This is a partial answer: the critical sets for `k ≥ 4`, in particular the suspected first non-manifold case
`(n, k) = (2, 5)`, are not covered, and the manifold structure for `k = 2, 3` is not stated in the theorem.
-/

namespace OMA.S_mo_497414_c2

/-- Configurations of `k` distinct points on the unit sphere of `ℝⁿ⁺¹`. -/
def Conf (k n : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | (∀ i, ‖p i‖ = 1) ∧ Function.Injective p}

noncomputable def energy {k n : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / ‖p i - p j‖ else 0

/-- The energy is stationary at `p` along every great circle motion of a single point. -/
def IsCritical {k n : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ (i : Fin k) (v : EuclideanSpace ℝ (Fin (n + 1))), ‖v‖ = 1 → inner ℝ (p i) v = 0 →
    HasDerivAt (fun t : ℝ => energy (Function.update p i (Real.cos t • p i + Real.sin t • v))) 0 0

theorem main : ∀ n : ℕ,
    (∀ p ∈ Conf 2 n, IsCritical p ↔ p 1 = -p 0) ∧
    (∀ p ∈ Conf 3 n, IsCritical p ↔ p 0 + p 1 + p 2 = 0) := by sorry

end OMA.S_mo_497414_c2
