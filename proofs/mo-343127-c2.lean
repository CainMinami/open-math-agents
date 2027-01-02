import OMAStatements.S_mo_343127_c2

open OMA.S_mo_343127_c2

private theorem rigid : Algebra.FormallyUnramified R C := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI x y h
  have same (e : C) (he : e * e = e) : x e = y e := by
    apply eq_of_isNilpotent_sub_of_isIdempotentElem
    · exact (map_mul x e e).symm.trans (congrArg x he)
    · exact (map_mul y e e).symm.trans (congrArg y he)
    · have hm : x e - y e ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun h e)
      refine ⟨2, ?_⟩
      have hp := Ideal.pow_mem_pow hm 2
      rwa [hI, Ideal.mem_bot] at hp
  apply AlgHom.ext
  rintro ⟨a,b⟩
  have decomp : (a,b) = algebraMap R C a * (1,0) + algebraMap R C b * (0,1) := by
    ext <;> simp [C, Algebra.algebraMap_eq_smul_one]
  rw [decomp, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    x.commutes, y.commutes, x.commutes, y.commutes,
    same (1,0) (by simp [C]), same (0,1) (by simp [C])]

theorem OMA.solution : type_of% @OMA.S_mo_343127_c2.main := by
  intro A _ _ _ _ G H i q _ _ hex
  have : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyUnramified R C := rigid
  have : Algebra.FormallyUnramified R A := by
    rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro B _ _ I hI x y h
    let := G.group B
    let := H.group B
    let := G.group (B ⧸ I)
    let := H.group (B ⧸ I)
    let f := Ideal.Quotient.mkₐ R I
    obtain ⟨mi, mq, _, ker⟩ := hex B
    obtain ⟨mi', _, inj, _⟩ := hex (B ⧸ I)
    let Q : Points A B →* Points C B := MonoidHom.mk' (fun t => t.comp q) mq
    let F : Points A B →* Points A (B ⧸ I) :=
      MonoidHom.mk' (fun t => f.comp t) (H.natural f)
    let J : Points C (B ⧸ I) →* Points A (B ⧸ I) :=
      MonoidHom.mk' (fun t => t.comp i) mi'
    let L : Points C B →* Points C (B ⧸ I) :=
      MonoidHom.mk' (fun t => f.comp t) (G.natural f)
    have hl : Function.Injective L := Algebra.FormallyUnramified.comp_injective I hI
    have eq : Q x = Q y := hl (congrArg (fun t : Points A (B ⧸ I) => t.comp q) h)
    have k : Q (x / y) = 1 := by rw [map_div, div_eq_one.mpr eq]
    obtain ⟨z, hz⟩ := (ker (x / y)).mp k
    have ez : z = 1 := by
      apply hl
      rw [map_one]
      change Function.Injective J at inj
      apply inj
      rw [map_one]
      change F (z.comp i) = 1
      change F x = F y at h
      rw [hz, map_div, div_eq_one.mpr h]
    apply div_eq_one.mp
    rw [← hz, ez]
    exact map_one (MonoidHom.mk' (fun t : Points C B => t.comp i) mi)
  exact Algebra.Etale.of_formallyUnramified_of_flat
