import OMAStatements.S_mo_262823_c2

open NumberField NumberField.InfinitePlace

theorem OMA.solution : type_of% @OMA.S_mo_262823_c2.main := by
  classical
  intro K _ _ _ _ _
  let φ : K →+* ℂ := Classical.arbitrary _
  obtain ⟨v, hv⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K (mk φ)
  let G := K ≃ₐ[ℚ] K
  let x : G → K := fun g => g (v : K)
  have hx (g : G) : x g ≠ 0 := (map_ne_zero g).mpr (NumberField.Units.coe_ne_zero v)
  have hn : (∏ g : G, x g ^ 2) = 1 := by
    rw [Finset.prod_pow]
    unfold x G
    rw [← Algebra.norm_eq_prod_automorphisms, ← map_pow]
    have h := NumberField.Units.norm K v
    rw [← sq_abs, h, one_pow, map_one]
  refine ⟨v ^ 2, fun a => ?_⟩
  simp only [NumberField.Units.coe_pow, map_pow]
  change (∏ g : G, (x g ^ 2) ^ a g) = 1 ↔ _
  constructor
  · intro ha
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    refine ⟨a m, fun j => ?_⟩
    by_contra hj
    let ψ := φ.comp m.symm.toRingEquiv.toRingHom
    have neg (g : G) (hg : g ≠ m) : Real.log ‖ψ (x g)‖ < 0 := by
      apply hv (mk (ψ.comp g.toRingEquiv.toRingHom))
      intro he
      have e := congrArg InfinitePlace.embedding he
      rw [embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _),
        embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)] at e
      apply hg
      ext z
      have ez : φ (m.symm (g z)) = φ z := DFunLike.congr_fun e z
      exact m.symm_apply_eq.mp (φ.injective ez)
    have rel : (∏ g : G, (x g ^ 2) ^ (a g - a m)) = 1 := by
      simp_rw [zpow_sub₀ (pow_ne_zero 2 (hx _))]
      rw [Finset.prod_div_distrib, ha, Finset.prod_zpow, hn, one_zpow, div_one]
    have h := congrArg (fun z => Real.log ‖ψ z‖) rel
    rw [map_prod, norm_prod, Real.log_prod, map_one, norm_one, Real.log_one] at h
    · simp only [map_zpow₀, map_pow, norm_zpow, norm_pow, Real.log_zpow, Real.log_pow] at h
      apply (ne_of_lt (Finset.sum_neg' _ _)) h
      · intro g _
        by_cases eg : g = m
        · simp [eg]
        exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast sub_nonneg.mpr (hm g (by simp)))
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg g eg).le)
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        exact mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr (lt_of_le_of_ne (hm j (by simp)) (Ne.symm hj)))
          (mul_neg_of_pos_of_neg (by norm_num) (neg j (fun e => hj (e ▸ rfl))))
    · intro g _
      exact norm_ne_zero_iff.mpr ((map_ne_zero ψ).mpr (zpow_ne_zero _ (pow_ne_zero _ (hx g))))
  · rintro ⟨c, hc⟩
    simp_rw [hc]
    rw [Finset.prod_zpow, hn, one_zpow]
