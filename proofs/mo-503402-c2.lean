import OMAStatements.S_mo_503402_c2
import Mathlib

namespace W14_mo_503402

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

theorem key {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasBinaryProducts D]
    (A : D) [(prod.functor.obj A).IsLeftAdjoint] : IsZero A := by
  let adj := Adjunction.ofIsLeftAdjoint (prod.functor.obj A)
  have e : (prod.fst : A ⨯ (0 : D) ⟶ A) = 0 :=
    (adj.homEquiv _ _).injective ((isZero_zero D).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 A = prod.lift (𝟙 A) 0 ≫ (prod.fst : A ⨯ (0 : D) ⟶ A) := (prod.lift_fst _ _).symm
    _ = 0 := by rw [e, comp_zero]

theorem nonzero (G : Type) [Groupoid G] [Nonempty G] :
    ∃ A : OMA.S_mo_503402_c2.ChnFib G, ¬ IsZero A := by
  refine ⟨(Functor.const G).obj
    ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)), fun h => ?_⟩
  obtain ⟨g⟩ := ‹Nonempty G›
  have h1 := Functor.map_isZero ((evaluation G _).obj g) h
  have h2 := Functor.map_isZero (HomologicalComplex.eval (ModuleCat.{0} ℤ) _ 0) h1
  have h3 : IsZero (ModuleCat.of ℤ ℤ) := h2
  rw [ModuleCat.isZero_iff_subsingleton] at h3
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

end W14_mo_503402

open W14_mo_503402 in
theorem OMA.solution : type_of% @OMA.S_mo_503402_c2.main := by
  intro G _ _
  exact ⟨nonzero G, fun A _ => key A⟩
