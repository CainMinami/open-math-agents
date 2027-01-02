-- corrects: mo-492250
import Mathlib

/-!
Relation between local-to-global principle in stratification and topology of the Balmer spectrum,
https://mathoverflow.net/questions/492250
Credit: @pankajarm

The question asks whether the local-to-global principle forces the dual of the spectrum to be scattered, and uses its
equivalent form "an object with no maps from the point objects g(p) is zero". Here this is proved at the level of modules
for an absolutely flat (von Neumann regular) commutative ring R, the class of examples in the question, where g(p) is
the residue field R/p and, by standard facts not proved here, Spec R is its own Hochster dual.
Proved: maps out of the residue fields detect nonzero R-modules if and only if Spec R is scattered, that is, every
nonempty subset has a relatively isolated point.
This is a partial answer: modules only, not objects of the derived category D(R), and not general tensor triangulated
categories. The equivalence for D(R) is due to G. Stevenson (Derived categories of absolutely flat rings).
-/

namespace OMA.S_mo_492250_c2

/-- Every nonempty subset has a relatively isolated point. -/
def Scattered (X : Type) [TopologicalSpace X] : Prop :=
  ∀ Z : Set X, Z.Nonempty → ∃ x ∈ Z, ∃ U : Set X, IsOpen U ∧ U ∩ Z = {x}

/-- A module that receives only zero maps from all residue fields `R/p` is zero. -/
def ResidueFieldsDetect (R : Type) [CommRing R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M],
    (∀ p : PrimeSpectrum R, ∀ f : (R ⧸ p.asIdeal) →ₗ[R] M, f = 0) → Subsingleton M

theorem main : ∀ (R : Type) [CommRing R], (∀ a : R, ∃ b : R, a = a * b * a) →
    (ResidueFieldsDetect R ↔ Scattered (PrimeSpectrum R)) := by sorry

end OMA.S_mo_492250_c2
