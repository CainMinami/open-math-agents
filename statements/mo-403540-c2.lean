-- corrects: mo-403540
import Mathlib

/-!
MathOverflow 403540. We use the minimal unitization convention, including for
nonunital algebras. The original algebra is the isometrically embedded ideal
with zero scalar coordinate. For a unital algebra the extra scalar summand
has no effect on conjugacy.

The three answers are a unitary extension property for partial isometries,
a condition on the path components met by each projection's centralizer,
and unconditional equality for norm-approximate conjugacy.
-/

namespace OMA.S_mo_403540_c2

open scoped CStarAlgebra

def projections (A : Type) [NonUnitalCStarAlgebra A] : Set A⁺¹ :=
  {p | p.fst = 0 ∧ IsStarProjection p}

noncomputable def conjBy {B : Type} [CStarAlgebra B] (u : unitary B) (p : B) : B :=
  (u : B) * p * star (u : B)

def UnitaryEq {B : Type} [CStarAlgebra B] (p q : B) : Prop :=
  ∃ u : unitary B, conjBy u p = q

def MvN {A : Type} [NonUnitalCStarAlgebra A] (p q : A⁺¹) : Prop :=
  ∃ v : A⁺¹, v.fst = 0 ∧ star v * v = p ∧ v * star v = q

theorem main : ∀ (A : Type) [NonUnitalCStarAlgebra A],
    ((∀ p ∈ projections A, ∀ q ∈ projections A, UnitaryEq p q ↔ MvN p q) ↔
      (∀ v : A⁺¹, v.fst = 0 → v * star v * v = v →
        ∃ u : unitary A⁺¹, (u : A⁺¹) * (star v * v) = v)) ∧
    ((∀ p ∈ projections A, ∀ q ∈ projections A,
        UnitaryEq p q ↔ JoinedIn (projections A) p q) ↔
      (∀ p ∈ projections A, ∀ u : unitary A⁺¹,
        ∃ w : unitary A⁺¹, Joined u w ∧ Commute (w : A⁺¹) p)) ∧
    (∀ p ∈ projections A, ∀ q ∈ projections A,
      UnitaryEq p q ↔ q ∈ closure (Set.range fun u : unitary A⁺¹ => conjBy u p)) := by
  sorry

end OMA.S_mo_403540_c2
