import OMAStatements.S_mo_45610_c2
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace SchurW3g

theorem zero_or_iso {C : Type} [Category.{0} C] [Preadditive C] [HasKernels C] {X Y : C}
    [Simple X] [Simple Y] (f : X ⟶ Y) : IsIso f ∨ f = 0 := by
  by_cases h : f = 0
  · exact Or.inr h
  · left
    have : Mono f := mono_of_nonzero_from_simple h
    exact isIso_of_mono_of_nonzero h

theorem scalar (𝕜 : Type) {C : Type} [Field 𝕜] [IsAlgClosed 𝕜] [Category.{0} C] [Preadditive C]
    [Linear 𝕜 C] [HasKernels C] (X : C) [Simple X] [I : FiniteDimensional 𝕜 (X ⟶ X)]
    (f : X ⟶ X) : ∃ c : 𝕜, f = c • 𝟙 X := by
  have : Nontrivial (End X) := nontrivial_of_ne (𝟙 X) 0 (id_nonzero X)
  have : FiniteDimensional 𝕜 (End X) := I
  -- an eigenvalue `c` of `f` in the finite dimensional algebra `End X`
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional 𝕜 (End.of f)
  refine ⟨c, ?_⟩
  rw [spectrum.mem_iff, IsUnit.sub_iff, isUnit_iff_isIso] at hc
  rcases zero_or_iso (End.of f - algebraMap 𝕜 (End X) c : X ⟶ X) with h | h
  · exact absurd h hc
  · rw [sub_eq_zero, Algebra.algebraMap_eq_smul_one] at h
    exact h

end SchurW3g

open SchurW3g in
theorem OMA.solution : type_of% @OMA.S_mo_45610_c2.main := by
  intro 𝕜 C _ _ _ _ _ _ X Y _ _ _
  refine ⟨zero_or_iso, scalar 𝕜 X, ?_, ?_, ?_⟩
  · intro f g
    obtain ⟨c, rfl⟩ := scalar 𝕜 X f
    obtain ⟨d, rfl⟩ := scalar 𝕜 X g
    simp [smul_smul, mul_comm c d]
  · rcases subsingleton_or_nontrivial (X ⟶ Y) with h | h
    · rw [Module.finrank_zero_of_subsingleton]
      exact zero_le_one
    · obtain ⟨f, nz⟩ := (nontrivial_iff_exists_ne 0).mp h
      have fi : IsIso f := (zero_or_iso f).resolve_right nz
      refine finrank_le_one f ?_
      intro g
      obtain ⟨c, w⟩ := scalar 𝕜 X (g ≫ inv f)
      refine ⟨c, ?_⟩
      have := w =≫ f
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Linear.smul_comp,
        Category.id_comp] at this
      exact this.symm
  · intro _
    exact finrank_hom_simple_simple_eq_one_iff 𝕜 X Y
