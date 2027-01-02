import OMAStatements.S_mo_245392_c2

open CategoryTheory MonoidalCategory

private abbrev D := Discrete Unit
private abbrev P := D ⥤ Type

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245392_c2.main) := by
  intro h
  let : SymmetricCategory D := {
    braiding X Y := eqToIso (Subsingleton.elim _ _) }
  have hc : ∀ X : D, (tensorLeft X).IsRightAdjoint := by
    intro X
    rw [show X = 𝟙_ D from Subsingleton.elim _ _]
    exact Functor.isRightAdjoint_of_iso (leftUnitorNatIso D).symm
  obtain ⟨m, hr⟩ := h D hc
  let I := @tensorUnit P _ m.toMonoidalCategoryStruct
  let B : P := (Functor.const D).obj Bool
  let Z : P := (Functor.const D).obj Empty
  let d : D := Discrete.mk ()
  have e : ∀ A : P, ∃ L : P, Nonempty ((L ⟶ I) ≃ (B ⟶ A)) := by
    intro A
    obtain ⟨F, ⟨adj⟩⟩ := (hr A).exists_leftAdjoint
    refine ⟨F.obj B, ⟨(adj.homEquiv B I).trans ?_⟩⟩
    exact Iso.homCongr (Iso.refl B) (@rightUnitor P _ m.toMonoidalCategoryStruct A)
  obtain ⟨L, ⟨b⟩⟩ := e B
  obtain ⟨K, ⟨z⟩⟩ := e Z
  by_cases hi : Nonempty (I.obj d)
  · let f : K ⟶ I := Discrete.natTrans fun i =>
      TypeCat.ofHom fun _ => (show d = i from Subsingleton.elim _ _) ▸ hi.some
    exact Empty.elim ((z f).app d true)
  · let g : B ⟶ B := Discrete.natTrans fun _ => TypeCat.ofHom Bool.not
    have he : b.symm (𝟙 B) = b.symm g := by
      apply NatTrans.ext
      funext i
      rw [show i = d from Subsingleton.elim _ _]
      ext x
      exact (hi ⟨(b.symm g).app d x⟩).elim
    have bad : true = false := congrArg (fun f : B ⟶ B => f.app d true) (b.symm.injective he)
    contradiction
