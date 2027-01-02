import OMAStatements.S_mo_87810_c2

open CategoryTheory Limits SheafOfModules OMA.S_mo_87810_c2

noncomputable section

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{0}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{0}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
  {W V : C} {q : W ⟶ V}
  {T : SheafOfModules.{0} (R.over W) ⥤ SheafOfModules.{0} (R.over V)}

/- By adjunction, maps out of the extension of a free module are families
of sections with one index for the basis and one for the sheet. -/
private def onFree (adj : T ⊣ overMap R q) (d : SplitSections R q) (I : Type) :
    free (R := R.over V) (I × d.sheets) ≅ T.obj (free I) := by
  let e (N : SheafOfModules.{0} (R.over V)) :
      (T.obj (free I) ⟶ N) ≃ (free (I × d.sheets) ⟶ N) :=
    (adj.homEquiv (free I) N).trans <|
      ((overMap R q).obj N).freeHomEquiv.trans <|
      (Equiv.arrowCongr (Equiv.refl I) (d.split N)).trans <|
      (Equiv.curry I d.sheets N.sections).symm.trans N.freeHomEquiv.symm
  refine Coyoneda.ext _ _ (fun {N} => (e N).symm) (fun {N} => e N)
    (fun {_} _ => Equiv.apply_symm_apply _ _) (fun {_} _ => Equiv.symm_apply_apply _ _) ?_
  intro N N' f g
  apply N'.freeHomEquiv.injective
  funext ⟨i, j⟩
  simp only [e, Equiv.trans_apply, freeHomEquiv_comp_apply, Equiv.apply_symm_apply,
    adj.homEquiv_naturality_right]
  exact d.natural g (((overMap R q).obj N).freeHomEquiv ((adj.homEquiv (free I) N) f) i) j

private def transportPresentation (adj : T ⊣ overMap R q) (d : SplitSections R q)
    {M : SheafOfModules.{0} (R.over W)} (P : M.Presentation) :
    (T.obj M).Presentation := by
  letI := adj.isLeftAdjoint
  let a := onFree adj d P.relations.I
  let b := onFree adj d P.generators.I
  let r := (freeHomEquiv _).symm P.relations.s
  refine presentationOfIsCokernelFree
    (a.hom ≫ T.map r ≫ T.map (kernel.ι P.generators.π) ≫ b.inv)
    (b.hom ≫ T.map P.generators.π) ?_ ?_
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      kernel.condition, Functor.map_zero, comp_zero]
  · refine IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk a.symm b.symm (by simp [r]) (by simp)) _ _ ?_
      (isColimitOfPreserves T P.isColimit)
    exact Cocone.ext (Iso.refl _) (by
      rintro (_ | _) <;> simp [r, ← Functor.map_comp])

end

theorem OMA.solution : type_of% @OMA.S_mo_87810_c2.main := by
  intro C cat products J R sh w sh' w' U L adj A V cover T localAdj baseChange split charts M hM
  refine QuasicoherentData.isQuasicoherent
    { I := A, X := V, coversTop := cover, presentation := ?_ }
  intro a
  let P := transportPresentation (localAdj a) (split a) (charts M hM a).some
  exact P.ofIsIso ((baseChange a).app M).inv
