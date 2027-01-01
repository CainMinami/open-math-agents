-- corrects: mo-342659
import Mathlib

/-!
MathOverflow 342659. The p-typical Witt construction gives an example
distinct from perfectoid tilting. Both categories carry all unital ring
homomorphisms, including on the characteristic zero side. In particular
we impose no continuity, Frobenius or Witt coordinate conditions on maps.
-/
namespace OMA.S_mo_342659_c2
open CategoryTheory

variable (p : ℕ) [Fact p.Prime]

abbrev Bases := { R : CommRingCat.{0} // Nontrivial R ∧ CharP R p ∧ PerfectRing R p }

abbrev PerfectRings :=
  InducedCategory CommRingCat.{0} (fun R : Bases p => R.val)

/-- The full category of rings Wₚ(R), presented by their residue rings. -/
abbrev WittRings :=
  InducedCategory CommRingCat.{0} (fun R : Bases p => CommRingCat.of (WittVector p R.val))

theorem main :
    (∀ R : Bases p, CharZero (WittVector p R.val)) ∧
    (∀ R S : Bases p, Function.Bijective
      (WittVector.map (p := p) : (R.val →+* S.val) →
        (WittVector p R.val →+* WittVector p S.val))) ∧
    Nonempty (PerfectRings p ≌ WittRings p) := by sorry

end OMA.S_mo_342659_c2
