import OMAReductions.R_mo_198739_R1_H4_R1
import Mathlib

open AlgebraicGeometry CategoryTheory IntermediateField

theorem OMA.solution : OMA.R_mo_198739_R1_H4_R1.H1 := by
  intro L _ _ H X p hp
  -- Express p by its image x and a map from the residue field at x.
  obtain ⟨⟨x, f⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective p
  let i := X.fromSpecResidueField x
  change ∀ σ : H, Spec.map _ ≫ (Spec.map f ≫ i) = Spec.map f ≫ i at hp
  have fixed (y : X.residueField x) : f y ∈ fixedField H := by
    rw [mem_fixedField_iff]
    intro σ hσ
    have e := hp ⟨σ, hσ⟩
    rw [← Category.assoc, ← Spec.map_comp, cancel_mono, Spec.map_inj] at e
    exact congrArg (fun g : X.residueField x ⟶ CommRingCat.of L => g y) e
  let g : X.residueField x →+* fixedField H :=
    f.hom.codRestrict (fixedField H) fixed
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ i, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  rfl
