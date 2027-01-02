import OMAStatements.S_mo_272537_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_272537_c2.main := by
  intro C _ _ _ _ _ h
  constructor
  · intro X Y Z f g _
    haveI : HasEqualizers C := Preadditive.hasEqualizers_of_hasKernels
    haveI : HasFiniteLimits C :=
      Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products
    infer_instance
  · intro X Y f
    haveI : Mono (coimageImageComparison f) := (h f).1
    refine ⟨Abelian.coimage f, Abelian.coimage.π f,
      coimageImageComparison f ≫ Abelian.image.ι f, ?_, inferInstance,
      coimage_image_factorisation f⟩
    change IsRegularEpi (coequalizer.π (kernel.ι f) 0)
    infer_instance
