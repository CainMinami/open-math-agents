-- corrects: mo-127212
import Mathlib

/-!
MathOverflow 127212. We use iterated polynomials, first X and then Y.
The parameter closed requires a nonzero choice at every stage for maximal ideals.
The residue field at P is the fraction field of the preceding ring modulo P.
Thus the first polynomial is over ℚ or 𝔽_p, and the second is over a rational
function field or a simple algebraic extension of that same field.
-/
namespace OMA.S_mo_127212_c2

open Polynomial

abbrev ZXY := Polynomial (Polynomial ℤ)

def Allowed (closed : Prop) {A : Type} [CommRing A] (a : A) : Prop :=
  Irreducible a ∨ (¬ closed ∧ a = 0)

def IntegerList (closed : Prop) (P : Ideal ℤ) : Prop :=
  ∃ a : ℤ, Allowed closed a ∧ P = Ideal.span {a}

/-- Reduce coefficients into the preceding residue field and test divisibility.
For the zero choice the test means that all coefficients vanish there. -/
def ExtendList (closed : Prop) {A : Type} [CommRing A]
    (previous : Ideal A → Prop) (Q : Ideal A[X]) : Prop :=
  ∃ (P : Ideal A) (_ : P.IsPrime), previous P ∧
    ∃ g : Polynomial P.ResidueField, Allowed closed g ∧
      ∀ f : A[X], f ∈ Q ↔ g ∣ f.map (algebraMap A P.ResidueField)

def PlaneList (closed : Prop) : Ideal ZXY → Prop :=
  ExtendList closed (ExtendList closed (IntegerList closed))

/-- The second classification works for every quotient, including all
codimension-two ideals with finite free quotient over the integers. -/
theorem main :
    (∀ P : Ideal ZXY, P.IsPrime ↔ PlaneList False P) ∧
    (∀ I M : Ideal ZXY, (I ≤ M ∧ M.IsMaximal) ↔
      (PlaneList True M ∧ ∀ f ∈ I, f ∈ M)) := by sorry

end OMA.S_mo_127212_c2
