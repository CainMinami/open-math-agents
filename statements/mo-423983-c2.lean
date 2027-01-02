-- corrects: mo-423983
import Mathlib

/-!
The geometry of the group of automorphisms of a manifold, https://mathoverflow.net/questions/423983
Credit: @pankajarm
This is a partial answer. It corrects the premise of the question that complete vector fields form a Lie algebra, and
gives one class for which the premise holds. (1) On the plane there are smooth complete vector fields V, W (the proof uses
V = (y, 0), W = (0, x^2)) such that neither V + W nor the Lie bracket [V, W] is complete. (2) On every complete normed
space, for smooth V, W of compact support: V is complete, and V + W and [V, W] are again smooth, of compact support and
complete; so the compactly supported smooth fields are a Lie algebra of generators of one-parameter groups.
Complete means that an integral curve defined for all times starts at every point. The topology and differentiable
structure of Diff(M), and manifolds other than normed spaces, are not covered.
-/

namespace OMA.S_mo_423983_c2

open scoped ContDiff

/-- Through every point there is an integral curve defined for all times. -/
def Complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) : Prop :=
  ∀ p : E, ∃ c : ℝ → E, c 0 = p ∧ ∀ t, HasDerivAt c (V (c t)) t

theorem main :
    (∃ V W : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ Complete V ∧ Complete W ∧
      ¬ Complete (V + W) ∧ ¬ Complete (VectorField.lieBracket ℝ V W)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (V W : E → E),
      ContDiff ℝ ∞ V → HasCompactSupport V → ContDiff ℝ ∞ W → HasCompactSupport W →
      Complete V ∧
      (ContDiff ℝ ∞ (V + W) ∧ HasCompactSupport (V + W) ∧ Complete (V + W)) ∧
      (ContDiff ℝ ∞ (VectorField.lieBracket ℝ V W) ∧
        HasCompactSupport (VectorField.lieBracket ℝ V W) ∧
        Complete (VectorField.lieBracket ℝ V W))) := by sorry

end OMA.S_mo_423983_c2
