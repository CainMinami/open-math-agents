-- corrects: mo-118460
import Mathlib

/-!
https://mathoverflow.net/questions/118460

We use the pointed-set model of F₁-linear algebra. The free object has n
nonzero basis elements. Maps are partial injections, represented after
extension to ℤ by zero-one matrices with at most one 1 per row and column.
For the standard dot product we impose the two inverse-transpose equations
(which themselves force the partial injection condition), and impose
orientation by determinant one after extension to ℤ. This specifies the
model and does not assert independence of a choice of F₁ geometry.
-/

namespace OMA.S_mo_118460_c2
open Matrix

def orthogonalPoints (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ Aᵀ * A = 1 ∧ A * Aᵀ = 1

def specialPoints (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  orthogonalPoints n A ∧ A.det = 1

def action (n : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℤ :=
  Matrix.permMatrixHom

/-- The natural permutation representation identifies Sₙ with Oₙ(F₁)
and restricts to an isomorphism of Alt(n) onto SOₙ(F₁). -/
theorem main : ∀ n : ℕ, Function.Injective (action n) ∧
    Set.range (action n) = {A | orthogonalPoints n A} ∧
    Set.range ((action n).comp (alternatingGroup (Fin n)).subtype) =
      {A | specialPoints n A} := by sorry

end OMA.S_mo_118460_c2
