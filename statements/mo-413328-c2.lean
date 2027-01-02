-- corrects: mo-413328
import Mathlib

/-!
When exponential map is 1-1 from vector fields to diffeomorphisms, https://mathoverflow.net/questions/413328
Credit: @pankajarm
Partial answer: the line and the plane. For a vector field V, Exp(V) is the time-one map of its flow.
(1) On M = R the map Exp is 1-1 on compactly supported vector fields of class C^1 (hence of class C^k for every k ≥ 1):
two such fields whose flows have the same time-one map are equal.
(2) On M = R^2, modelled as the complex plane, it is not: there are two different compactly supported smooth vector fields
whose flows have the same time-one map. The idea of using rotations is from Benoît Kloeckner's comment.
So contractibility of M is not enough. Left open here: all other manifolds M. Existence of flows on the line is not proved,
it is the standard theorem on ordinary differential equations; in (1) the flows are part of the data.
-/

namespace OMA.S_mo_413328_c2

open scoped ContDiff

/-- phi is the flow of V: phi t x is the position at time t of the solution starting at x. -/
def IsFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (phi : ℝ → E → E) :
    Prop :=
  ∀ x, phi 0 x = x ∧ ∀ t, HasDerivAt (fun s => phi s x) (V (phi t x)) t

theorem main :
    (∀ V W : ℝ → ℝ, ContDiff ℝ 1 V → ContDiff ℝ 1 W → HasCompactSupport V → HasCompactSupport W →
      ∀ phi psi : ℝ → ℝ → ℝ, IsFlow V phi → IsFlow W psi → phi 1 = psi 1 → V = W) ∧
    (∃ V W : ℂ → ℂ, ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ HasCompactSupport V ∧ HasCompactSupport W ∧
      ∃ phi psi : ℝ → ℂ → ℂ, IsFlow V phi ∧ IsFlow W psi ∧ phi 1 = psi 1 ∧ V ≠ W) := by sorry

end OMA.S_mo_413328_c2
