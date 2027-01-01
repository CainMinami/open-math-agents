import OMAStatements.S_mo_487670

-- Reduction mo-487670.R1 of Question on the fiber of the double suspension
-- Credit: @adavidzh

namespace OMA.R_mo_487670_R1
open OMA.S_mo_487670
open Topology unitInterval

/-- First half. -/
def H1 : Prop :=
  ∀ (p n : ℕ), p % 2 = 0 → p.Prime → p ≠ 2 → 1 ≤ n →
    ∀ (Sbig : PLocSphere p (2 * n * p - 1))
      (Sbig2 : PLocSphere p (2 * n * p - 1 + 2))
      (Ssmall : PLocSphere p (2 * n - 1))
      (Ssmall2 : PLocSphere p (2 * n - 1 + 2))
      (Ebig : PLocDoubleSusp Sbig Sbig2)
      (Esmall : PLocDoubleSusp Ssmall Ssmall2)
      (H : HStructure (hofib Ebig.E2))
      (coH : CoHStructure Sbig.space)
      (null : PHomotopy (powMap H p) (PMap.const _ _))
      (compat : PHomotopy ((degCoH coH p).comp (hofibProj Ebig.E2))
        ((hofibProj Ebig.E2).comp (powMap H p))),
      Nonempty (HEquiv
        (hofib ((inducedMap H (hofibProj Ebig.E2) (degCoH coH p) compat).comp
          (sectionMap H null)))
        (hofib Esmall.E2))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p n : ℕ), p % 2 ≠ 0 → p.Prime → p ≠ 2 → 1 ≤ n →
    ∀ (Sbig : PLocSphere p (2 * n * p - 1))
      (Sbig2 : PLocSphere p (2 * n * p - 1 + 2))
      (Ssmall : PLocSphere p (2 * n - 1))
      (Ssmall2 : PLocSphere p (2 * n - 1 + 2))
      (Ebig : PLocDoubleSusp Sbig Sbig2)
      (Esmall : PLocDoubleSusp Ssmall Ssmall2)
      (H : HStructure (hofib Ebig.E2))
      (coH : CoHStructure Sbig.space)
      (null : PHomotopy (powMap H p) (PMap.const _ _))
      (compat : PHomotopy ((degCoH coH p).comp (hofibProj Ebig.E2))
        ((hofibProj Ebig.E2).comp (powMap H p))),
      Nonempty (HEquiv
        (hofib ((inducedMap H (hofibProj Ebig.E2) (degCoH coH p) compat).comp
          (sectionMap H null)))
        (hofib Esmall.E2))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_487670.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p n
  by_cases hc : p % 2 = 0
  · exact @h1 p n hc
  · exact @h2 p n hc

end OMA.R_mo_487670_R1
