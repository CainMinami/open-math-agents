import OMAStatements.S_mo_363904

-- Reduction mo-363904.R1 of Interpolating between curves in different characteristics
-- Credit: @adavidzh

namespace OMA.R_mo_363904_R1
open OMA.S_mo_363904
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (_ : p ≠ q) (g : ℤ) (_ : 0 < g) (Cp : Scheme.{0}) (cp : Cp ⟶ Spec (CommRingCat.of (ZMod p))) (_ : Smooth cp) (_ : IsProper cp) (_ : GeometricallyConnected cp) (_ : topologicalKrullDim Cp = 1) (_ : HasGenus p g Cp) (Cq : Scheme.{0}) (cq : Cq ⟶ Spec (CommRingCat.of (ZMod q))) (_ : Smooth cq) (_ : IsProper cq) (_ : GeometricallyConnected cq) (_ : topologicalKrullDim Cq = 1) (_ : HasGenus q g Cq), p % 2 = 0 → ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℤ)),
        IsProper f ∧ Flat f ∧
          Nonempty (fiberOverPrime f p ≅ Over.mk cp) ∧
          Nonempty (fiberOverPrime f q ≅ Over.mk cq)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ) (_ : p.Prime) (_ : q.Prime) (_ : p ≠ q) (g : ℤ) (_ : 0 < g) (Cp : Scheme.{0}) (cp : Cp ⟶ Spec (CommRingCat.of (ZMod p))) (_ : Smooth cp) (_ : IsProper cp) (_ : GeometricallyConnected cp) (_ : topologicalKrullDim Cp = 1) (_ : HasGenus p g Cp) (Cq : Scheme.{0}) (cq : Cq ⟶ Spec (CommRingCat.of (ZMod q))) (_ : Smooth cq) (_ : IsProper cq) (_ : GeometricallyConnected cq) (_ : topologicalKrullDim Cq = 1) (_ : HasGenus q g Cq), p % 2 ≠ 0 → ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℤ)),
        IsProper f ∧ Flat f ∧
          Nonempty (fiberOverPrime f p ≅ Over.mk cp) ∧
          Nonempty (fiberOverPrime f q ≅ Over.mk cq)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_363904.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q _v1_0 _v2_0 _v3_0 g _v5_0 Cp cp _v8_0 _v9_0 _v10_0 _v11_0 _v12_0 Cq cq _v15_0 _v16_0 _v17_0 _v18_0 _v19_0
  by_cases hc : p % 2 = 0
  · exact @h1 p q _v1_0 _v2_0 _v3_0 g _v5_0 Cp cp _v8_0 _v9_0 _v10_0 _v11_0 _v12_0 Cq cq _v15_0 _v16_0 _v17_0 _v18_0 _v19_0 hc
  · exact @h2 p q _v1_0 _v2_0 _v3_0 g _v5_0 Cp cp _v8_0 _v9_0 _v10_0 _v11_0 _v12_0 Cq cq _v15_0 _v16_0 _v17_0 _v18_0 _v19_0 hc

end OMA.R_mo_363904_R1
