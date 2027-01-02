import OMAStatements.S_mo_69497_c2

theorem OMA.solution : type_of% @OMA.S_mo_69497_c2.main := by
  intro k A _ _ _ _
  let ε := Bialgebra.counitAlgHom k A
  let e : PrimeSpectrum A := ⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩
  let integral := fun b : A => b ≠ 0 ∧ ∀ a : A, a * b = ε a • b
  have : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  have : IsNoetherianRing A := isNoetherian_of_tower k (inferInstance : IsNoetherian k A)
  have : e.asIdeal.IsPrime := e.isPrime
  have hm : e.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have mem (a b : A) : a ∈ (Ideal.span {b}).annihilator ↔ a * b = 0 :=
    Submodule.mem_annihilator_span_singleton b a
  have fromAnn (b : A) (h : (Ideal.span {b}).annihilator = e.asIdeal) : integral b := by
    constructor
    · intro hb
      apply e.isPrime.ne_top
      rw [← h, Ideal.eq_top_iff_one, mem, hb, mul_zero]
    · intro a
      have ha : a - algebraMap k A (ε a) ∈ e.asIdeal := by
        change ε (a - algebraMap k A (ε a)) = 0
        rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
      rw [← h, mem, sub_mul, sub_eq_zero, ← Algebra.smul_def] at ha
      exact ha
  constructor
  · have hmin : e.asIdeal ∈ (Module.annihilator A A).minimalPrimes := by
      apply IsArtinianRing.mem_minimalPrimes
      rw [Module.annihilator_eq_bot.mpr inferInstance]
      exact bot_le
    have hass : IsAssociatedPrime e.asIdeal A :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A A hmin
    obtain ⟨_, b, hb⟩ := isAssociatedPrime_iff.mp hass
    refine ⟨b, fromAnn b ?_⟩
    ext a
    rw [mem, hb, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  · intro b
    refine ⟨fun hb => ?_, fun h => fromAnn b h.1⟩
    have hAnn : (Ideal.span {b}).annihilator = e.asIdeal := by
      apply Eq.symm
      apply hm.eq_of_le
      · intro ht
        apply hb.1
        have h1 : (1 : A) ∈ (Ideal.span {b}).annihilator := ht.symm ▸ Submodule.mem_top
        simpa using (mem 1 b).mp h1
      · intro a ha
        change ε a = 0 at ha
        rw [mem, hb.2 a, ha, zero_smul]
    refine ⟨hAnn, ?_, ?_⟩
    · rw [Module.support_eq_zeroLocus]
      change PrimeSpectrum.zeroLocus ((Ideal.span {b}).annihilator : Set A) = {e}
      rw [hAnn]
      ext p
      rw [PrimeSpectrum.mem_zeroLocus, Set.mem_singleton_iff]
      exact ⟨fun h => PrimeSpectrum.ext (hm.eq_of_le p.isPrime.ne_top h).symm,
        by rintro rfl; exact Set.Subset.rfl⟩
    · rw [pow_two, hb.2 b, smul_eq_zero, or_iff_left hb.1]
