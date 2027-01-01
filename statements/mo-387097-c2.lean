-- corrects: mo-387097
import Mathlib

/-!
For the general-properties question of https://mathoverflow.net/questions/387097
we prove global rigidity under compact perturbations of affine maps.
The first three power sums of the Gram eigenvalues determine their multiset
by Newton's identities. Thus this condition fixes all three singular values,
allowing multiplicities and zeros.
-/
namespace OMA.S_mo_387097_c2

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def gram (L : E →L[ℝ] E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => inner ℝ (L (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (L (EuclideanSpace.basisFun (Fin 3) ℝ j))

def ConstantSingularValues (f : E → E) : Prop :=
  ∀ x y : E, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    (gram (fderiv ℝ f x) ^ k).trace = (gram (fderiv ℝ f y) ^ k).trace

theorem main :
    ∀ (f : E → E), ContDiff ℝ 1 f → ConstantSingularValues f →
    ∀ (A : E →L[ℝ] E) (b : E), HasCompactSupport (fun x => f x - (A x + b)) →
    ∀ x, f x = A x + b := by sorry

end OMA.S_mo_387097_c2
