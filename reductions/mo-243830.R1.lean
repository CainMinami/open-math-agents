import OMAStatements.S_mo_243830

-- Reduction mo-243830.R1 of Is a Kummer surface unirational over a sufficiently large finite field of characteristic 2?
-- Credit: @adavidzh

namespace OMA.R_mo_243830_R1
open OMA.S_mo_243830
open AlgebraicGeometry CategoryTheory MonoidalCategory

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ (k : Type) [Field k] [Fintype k] [CharP k 2], N ≤ Fintype.card k →
      ∀ (A : Over (Spec (CommRingCat.of k)))
        [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
        topologicalKrullDim A.left = (2 : WithBot ℕ∞) →
        IsSupersingularAbelianSurface A →
        IsSimpleAbelianSurface A →
        IsKummerUnirational A

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ (k : Type) [Field k] [Fintype k] [CharP k 2], N ≤ Fintype.card k →
      ∀ (A : Over (Spec (CommRingCat.of k)))
        [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
        topologicalKrullDim A.left = (2 : WithBot ℕ∞) →
        IsSupersingularAbelianSurface A →
        IsSimpleAbelianSurface A →
        IsKummerUnirational A

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_243830.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_mo_243830_R1
