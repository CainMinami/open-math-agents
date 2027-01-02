-- corrects: mo-483060
import Mathlib

/-!
Classification of nilpotent orbits over local fields, https://mathoverflow.net/questions/483060
Credit: @pankajarm
The smallest case where a partition alone is not enough: 2 x 2 matrices under conjugation by SL_2(F), for an
arbitrary field F (so also R and Q_p). Since SL_2 = Sp_2 this is type C_1 for the symplectic group itself.
Proved: every nonzero nilpotent matrix is SL_2(F)-conjugate to some e(a) = (0 a; 0 0) with a nonzero;
e(a) and e(b) are conjugate exactly when b = a t^2 with t nonzero, so the orbits of the partition (2) are
labelled by F^*/F^*2; all nonzero nilpotents are conjugate under GL_2(F); and over the reals each nonzero nilpotent
is conjugate to exactly one of e(1), e(-1), which is the three-orbit list in the question.
This is a partial answer for n = 2. Larger rank, types B and D, and orbits over the ring of integers are not
covered. Note that the group here is SL_2(F), as in the asker's real example, not the F-points of the adjoint group.
-/

namespace OMA.S_mo_483060_c2

open Matrix

/-- The model nilpotent with upper right entry `a`. -/
def e {F : Type} [Field F] (a : F) : Matrix (Fin 2) (Fin 2) F := !![0, a; 0, 0]

/-- Conjugacy under `SL₂(F)`. -/
def SLConj {F : Type} [Field F] (A B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 ∧ g * A = B * g

/-- Conjugacy under `GL₂(F)`. -/
def GLConj {F : Type} [Field F] (A B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) F, g.det ≠ 0 ∧ g * A = B * g

theorem main :
    (∀ (F : Type) [Field F],
      (∀ A : Matrix (Fin 2) (Fin 2) F, IsNilpotent A → A ≠ 0 → ∃ a : F, a ≠ 0 ∧ SLConj A (e a)) ∧
      (∀ a b : F, a ≠ 0 → b ≠ 0 → (SLConj (e a) (e b) ↔ ∃ t : F, t ≠ 0 ∧ b = a * t ^ 2)) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) F, IsNilpotent A → A ≠ 0 → IsNilpotent B → B ≠ 0 →
        GLConj A B)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsNilpotent A → A ≠ 0 →
      Xor (SLConj A (e 1)) (SLConj A (e (-1)))) := by sorry

end OMA.S_mo_483060_c2
