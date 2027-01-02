import OMAStatements.S_mo_472288_c2

-- Reduction mo-472288-c2.R1 of Galois ascent - When is a variety a Weil restriction?
-- Credit: @adavidzh

namespace OMA.R_mo_472288_c2_R1
open OMA.S_mo_472288_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- First half. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (X : Over (pt K)), Nonempty K → Variety X →
    ((∃ D : Candidate (base K L) X, Weil D) ↔
      ∃ D : Candidate (base K L) X, ProductTest D) ∧
    (∀ D : Candidate (base K L) X, Weil D ↔ ProductTest D) ∧
    (∀ (Z : Over (pt K)), Variety Z → ∀ (f : X ⟶ Z),
      ((∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D ∧ Weil F ∧ Induced D F f) ↔
       ∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        ProductTest D ∧ ProductTest F ∧ FiberTest D F f) ∧
      ∀ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D → Weil F → (Induced D F f ↔ FiberTest D F f))

/-- Second half. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (X : Over (pt K)), ¬ Nonempty K → Variety X →
    ((∃ D : Candidate (base K L) X, Weil D) ↔
      ∃ D : Candidate (base K L) X, ProductTest D) ∧
    (∀ D : Candidate (base K L) X, Weil D ↔ ProductTest D) ∧
    (∀ (Z : Over (pt K)), Variety Z → ∀ (f : X ⟶ Z),
      ((∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D ∧ Weil F ∧ Induced D F f) ↔
       ∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        ProductTest D ∧ ProductTest F ∧ FiberTest D F f) ∧
      ∀ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D → Weil F → (Induced D F f ↔ FiberTest D F f))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_472288_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K L _inst1 _inst2 _inst3 _inst4 _inst5 X
  by_cases hc : Nonempty K
  · exact @h1 K L _inst1 _inst2 _inst3 _inst4 _inst5 X hc
  · exact @h2 K L _inst1 _inst2 _inst3 _inst4 _inst5 X hc

end OMA.R_mo_472288_c2_R1
