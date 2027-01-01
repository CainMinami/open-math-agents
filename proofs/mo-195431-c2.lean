import OMAStatements.S_mo_195431_c2

open CategoryTheory AlgebraicTopology OMA.S_mo_195431_c2

private theorem pushChains {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (h : Continuous φ) : Induces φ := by
  refine ⟨h, ?_⟩
  intro f n x
  exact SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) Z x

theorem OMA.solution : type_of% @OMA.S_mo_195431_c2.main := by
  intro K _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro X
    exact ⟨fun n => ⟨(TopCat.toSSet.obj X).isColimitChainComplexXCofan Z n⟩,
      fun _ x => SSet.ιChainComplex_d _ Z x, ⟨TopCat.singularHomology₀Iso X Z⟩⟩
  · intro m n r l F G φ p hp
    apply pushChains
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    simp only [hp]
    exact (p j).continuous_eval.comp continuous_subtype_val
  · intro m n r l F G _ _ φ p _ hp
    choose y hy he using hp
    have cy : Continuous y := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      simp only [he]
      exact (p j).continuous_eval.comp continuous_subtype_val
    apply pushChains
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    rw [show φ ∘ Quot.mk _ = (Quot.mk _ : Cone K G → Proj K G) ∘ y from funext hy]
    exact continuous_quot_mk.comp cy
