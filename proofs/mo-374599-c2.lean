import OMAStatements.S_mo_374599_c2

open CategoryTheory Pretriangulated DerivedCategory Limits OMA.S_mo_374599_c2

theorem OMA.solution : type_of% @OMA.S_mo_374599_c2.main := by
  intro R _ _ _ T hT gap p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  let I := Plus.ι (C := ModuleCat.{0} R)
  let U := I.mapTriangle.obj T
  have hu : U ∈ distTriang _ := I.map_distinguished T hT
  let F := homologyFunctor (ModuleCat.{0} R) 0
  have hm : Mono ((H R i).map T.mor₁) := by
    apply (F.homologySequence_mono_shift_map_mor₁_iff U hu (i - 1) i (by omega)).2
    rcases gap i with h | h
    · exact h.eq_of_src _ _
    · exact h.eq_of_tgt _ _
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₂ U hu i)
  have inj := (ModuleCat.mono_iff_injective _).mp hm
  rcases associatedPrimes.subset_union_of_exact inj he hi with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)
