-- corrects: mo-391652
import Mathlib

/-!
MathOverflow 391652 asks for a non-iterative proof of the Banach inverse
function theorem. The proof method is a requirement on the solution.
The open image step uses the distance to a closed image, without iterates.
-/
namespace OMA.S_mo_391652_c2

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (a : E) (A : E ≃L[ℝ] F),
    ContDiffAt ℝ 1 f a → HasFDerivAt f (A : E →L[ℝ] F) a →
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ a ∈ e.source ∧
      ContDiffAt ℝ 1 e.symm (f a) ∧
      HasFDerivAt e.symm (A.symm : F →L[ℝ] E) (f a) := by sorry

end OMA.S_mo_391652_c2
