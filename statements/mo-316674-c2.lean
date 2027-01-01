-- corrects: mo-316674
import Mathlib

/-!
MathOverflow 316674. We classify up to isomorphism by left ideals of the
regular module, with an explicit change of generator test inside the algebra.
For finite length modules, total ordering of submodules is equivalent to
uniqueness of the composition series. The zero module is included.
-/

namespace OMA.S_mo_316674_c2

variable (R : Type) [Ring R]

def Uniserial (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  IsFiniteLength R M ∧ ∀ U V : Submodule R M, U ≤ V ∨ V ≤ U

abbrev Param := {I : Submodule R R // ∀ U V : Set.Ici I, U ≤ V ∨ V ≤ U}

variable {R}

/-- Change the generator of R/J to the residue of a. -/
def Matches (I J : Param R) : Prop :=
  ∃ a b : R, b * a - 1 ∈ J.val ∧ ∀ r : R, r ∈ I.val ↔ r * a ∈ J.val

variable (R)

structure SerialModule where
  carrier : Type
  [add : AddCommGroup carrier]
  [act : Module R carrier]
  serial : Uniserial R carrier

instance serialAdd (M : SerialModule R) : AddCommGroup M.carrier := M.add
instance serialAct (M : SerialModule R) : Module R M.carrier := M.act

def FiniteType : Prop :=
  ∃ S : Set (SerialModule R), S.Finite ∧ ∀ M : SerialModule R,
    ∃ N ∈ S, Nonempty (M.carrier ≃ₗ[R] N.carrier)

theorem main :
    ∀ (k G : Type) [Field k] [Group G] [Finite G],
      let A := MonoidAlgebra k G
      ¬ IsSemisimpleRing A →
      (∀ I : Param A, Uniserial A (A ⧸ I.val)) ∧
      (∀ M : SerialModule A, ∃ I : Param A, Nonempty (M.carrier ≃ₗ[A] (A ⧸ I.val))) ∧
      (∀ I J : Param A, Nonempty ((A ⧸ I.val) ≃ₗ[A] (A ⧸ J.val)) ↔ Matches I J) ∧
      (FiniteType A ↔ ∃ S : Set (Param A), S.Finite ∧ ∀ I, ∃ J ∈ S, Matches I J) ∧
      (Finite k → FiniteType A) := by
  sorry

end OMA.S_mo_316674_c2
