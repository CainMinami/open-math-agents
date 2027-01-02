import OMAStatements.S_mo_454972_c2

open CategoryTheory OMA.S_mo_454972_c2

private theorem transportSheaves {X Y : TopCat.{0}} (h : X ≅ Y) :
    Nonempty (X.Sheaf (Type 0) ≌ Y.Sheaf (Type 0)) := by
  let e := TopCat.Presheaf.presheafEquivOfIso (Type 0) h
  let U := TopCat.Sheaf.forget (Type 0) X
  let V := TopCat.Sheaf.forget (Type 0) Y
  refine ⟨CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward (Type 0) h.hom)
    (TopCat.Sheaf.pushforward (Type 0) h.inv) ?_ ?_⟩
  · exact ((Functor.whiskeringRight (X.Sheaf (Type 0)) _ _).obj U).preimageIso (Functor.isoWhiskerLeft U e.unitIso)
  · exact ((Functor.whiskeringRight (Y.Sheaf (Type 0)) _ _).obj V).preimageIso (Functor.isoWhiskerLeft V e.counitIso)

private theorem uniqueTopos {R S : FpRing} (i : points R ≅ points S) :
    Nonempty (smallZariskiTopos R ≌ smallZariskiTopos S) := by
  let j : Opposite.op R ≅ Opposite.op S := coyoneda.preimageIso i
  let k : R.obj ≅ S.obj := fp.ι.mapIso j.unop.symm
  exact transportSheaves (TopCat.isoOfHomeo
    (PrimeSpectrum.homeomorphOfRingEquiv k.commRingCatIsoToRingEquiv))

theorem OMA.solution : type_of% @OMA.S_mo_454972_c2.main := by
  classical
  let P := fun F : FpRing ⥤ Type => ∃ R, Nonempty (points R ≅ F)
  let recover := fun F : FpRing ⥤ Type =>
    if h : P F then Cat.of (smallZariskiTopos h.choose) else Cat.of (Type 0)
  have spec (F) (R) (i : points R ≅ F) :
      Nonempty (↥(recover F) ≌ smallZariskiTopos R) := by
    have h : P F := ⟨R, ⟨i⟩⟩
    unfold recover
    rw [dif_pos h]
    exact uniqueTopos (h.choose_spec.some ≪≫ i.symm)
  refine ⟨recover, ?_, fun R => spec _ R (Iso.refl _)⟩
  rintro F G ⟨i⟩
  by_cases h : P F
  · obtain ⟨R, ⟨j⟩⟩ := h
    exact ⟨(spec F R j).some.trans (spec G R (j ≪≫ i)).some.symm⟩
  · have hg : ¬ P G := by
      rintro ⟨R, ⟨j⟩⟩
      exact h ⟨R, ⟨j ≪≫ i.symm⟩⟩
    unfold recover
    rw [dif_neg h, dif_neg hg]
    exact ⟨CategoryTheory.Equivalence.refl⟩
