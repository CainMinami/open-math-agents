-- corrects: mo-124337
import Mathlib

/-!
MathOverflow 124337. Enumerate the subsets of the zero locus and retain
all those of greatest cardinality passing the polar pairing test.
The search takes exponential time in the size of the zero locus.
-/
namespace OMA.S_mo_124337_c2

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def good (q : QuadraticForm A M) (S : Finset M) : Prop :=
  (∀ x ∈ S, q x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → q (x + y) - q x - q y ≠ 0)

variable [Fintype M] [DecidableEq A] [DecidableEq M]

def candidates (q : QuadraticForm A M) : Finset (Finset M) :=
  (Finset.univ.filter fun x => q x = 0).powerset.filter fun S =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → q (x + y) - q x - q y ≠ 0

def largest (q : QuadraticForm A M) : Finset (Finset M) :=
  let C := candidates q
  C.filter fun S => S.card = C.sup Finset.card

theorem main : ∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]
    [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (q : QuadraticForm A M),
    (largest q).Nonempty ∧
    ∀ S, S ∈ largest q ↔ good q S ∧ ∀ T, good q T → T.card ≤ S.card := by
  sorry

end OMA.S_mo_124337_c2
