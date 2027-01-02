-- corrects: mo-513914
import Mathlib

/-!
Aschbacher classes of Omega_4^+(q), https://mathoverflow.net/questions/513914
Credit: @pankajarm
Model, over any field `F`: the natural module is `M_2(F) = F² ⊗ F²` with the quadratic form `det`, and `(A, B)` in
`SL_2(F) × SL_2(F)` acts by `X ↦ A X B⁻¹`. `Stab A B X` says that `(A, B)` preserves the line spanned by `X`, written without the
inverse as `A X = t X B` with `t ≠ 0`. Proved, as entries of the dictionary asked for (class C1, reducible subgroups):
(1) a singular line is spanned by a pure tensor `u ⊗ w`, and its stabiliser is of product type: `A` preserves the line of `u` and
`B` the line of the row vector `w`; (2) the stabiliser of the line of a nonsingular `X` (`det X ≠ 0`) is of diagonal type:
`A = ± X B X⁻¹`; (3) the stabiliser of the 2-space `u ⊗ F²` is {`A` preserves the line of `u`} × `SL_2(F)`, and symmetrically
for `F² ⊗ w`; these 2-spaces are totally singular.
This is a partial answer: the other Aschbacher classes, other subspaces and the question of a standard definition are not covered.
These facts are standard. The same model was used in the earlier formal statement for this question, for special vectors `X`.
-/

namespace OMA.S_mo_513914_c2

open Matrix

/-- `(A, B)` preserves the line spanned by `X` under `X ↦ A X B⁻¹`. -/
def Stab {F : Type} [Field F] (A B : SpecialLinearGroup (Fin 2) F) (X : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ t : F, t ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) * X = t • (X * (B : Matrix (Fin 2) (Fin 2) F))

theorem main : ∀ (F : Type) [Field F],
    (∀ X : Matrix (Fin 2) (Fin 2) F, X ≠ 0 → X.det = 0 → ∃ u w : Fin 2 → F, u ≠ 0 ∧ w ≠ 0 ∧ X = vecMulVec u w ∧
      ∀ A B : SpecialLinearGroup (Fin 2) F,
        Stab A B X ↔ (∃ a : F, (A : Matrix (Fin 2) (Fin 2) F) *ᵥ u = a • u) ∧ (∃ b : F, w ᵥ* (B : Matrix (Fin 2) (Fin 2) F) = b • w)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) F, X.det ≠ 0 → ∀ A B : SpecialLinearGroup (Fin 2) F,
      Stab A B X ↔ ((A : Matrix (Fin 2) (Fin 2) F) = X * (B : Matrix (Fin 2) (Fin 2) F) * X⁻¹ ∨ (A : Matrix (Fin 2) (Fin 2) F) = -(X * (B : Matrix (Fin 2) (Fin 2) F) * X⁻¹))) ∧
    (∀ u : Fin 2 → F, u ≠ 0 → ∀ A B : SpecialLinearGroup (Fin 2) F,
      (∀ w, (vecMulVec u w).det = 0) ∧
      ((∀ w, ∃ w', (A : Matrix (Fin 2) (Fin 2) F) * vecMulVec u w * ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = vecMulVec u w') ↔ ∃ a : F, (A : Matrix (Fin 2) (Fin 2) F) *ᵥ u = a • u) ∧
      ((∀ v, ∃ v', (A : Matrix (Fin 2) (Fin 2) F) * vecMulVec v u * ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = vecMulVec v' u) ↔ ∃ b : F, u ᵥ* (B : Matrix (Fin 2) (Fin 2) F) = b • u)) := by sorry

end OMA.S_mo_513914_c2
