import OMAStatements.S_mo_320540

-- Reduction mo-320540.R1 of Can semisimple orbits be written $\exp(\mathfrak{g})\cdot x$?
-- Credit: @adavidzh

namespace OMA.R_mo_320540_R1
open OMA.S_mo_320540
open NormedSpace
open scoped Matrix

/-- First half. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L] [LieAlgebra.IsSemisimple ℂ L] (x : L), Nonempty L → LieAlgebra.IsRegular ℂ x →
        (LieAlgebra.ad ℂ L x).IsSemisimple →
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L),
            {φ x | (φ : L ≃ₗ⁅ℂ⁆ L) (_ : IsInIdentityComponent b φ)} =
              {expAd b y x | (y : L)}

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [Module.Free ℂ L] [LieAlgebra.IsSemisimple ℂ L] (x : L), ¬ Nonempty L → LieAlgebra.IsRegular ℂ x →
        (LieAlgebra.ad ℂ L x).IsSemisimple →
          ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L),
            {φ x | (φ : L ≃ₗ⁅ℂ⁆ L) (_ : IsInIdentityComponent b φ)} =
              {expAd b y x | (y : L)}

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_320540.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L _inst1 _inst2 _inst3 _inst4 _inst5 x
  by_cases hc : Nonempty L
  · exact @h1 L _inst1 _inst2 _inst3 _inst4 _inst5 x hc
  · exact @h2 L _inst1 _inst2 _inst3 _inst4 _inst5 x hc

end OMA.R_mo_320540_R1
