import OMAStatements.S_mo_245434_c2

theorem OMA.solution : type_of% @OMA.S_mo_245434_c2.main := by
  intro R _ _ I hnf h
  have remove (J K : Ideal R) (hk : K.FG) (he : J ⊔ K = I) : J = I := by
    have hl : K ≤ J ⊔ IsLocalRing.maximalIdeal R * K := by
      calc
        K ≤ J ⊔ K := le_sup_right
        _ = IsLocalRing.maximalIdeal R * (J ⊔ K) := by rw [he]; exact h
        _ ≤ _ := by rw [Ideal.mul_sup]; exact sup_le_sup Ideal.mul_le_right le_rfl
    have hk' : K ≤ J := Submodule.le_of_le_smul_of_le_jacobson_bot hk
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge hl
    exact (sup_eq_left.mpr hk').symm.trans he
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, ?_⟩
  · intro hi
    exact hnf (hi.symm ▸ (Submodule.fg_bot : (⊥ : Ideal R).FG))
  constructor
  · intro S F hs hf
    apply remove _ (Ideal.span (S ∩ F)) (Submodule.fg_span (hf.subset Set.inter_subset_right))
    rw [← Ideal.span_union, Set.sdiff_union_inter, hs]
  · intro J hj
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (show ¬ (I : Set R) ⊆ (J : Set R) from hj.not_ge)
    refine ⟨J ⊔ Ideal.span {x}, lt_of_le_of_ne le_sup_left ?_, lt_of_le_of_ne
      (sup_le hj.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_⟩
    · intro he
      apply hn
      exact (show Ideal.span {x} ≤ J from sup_eq_left.mp he.symm)
        (Ideal.subset_span (Set.mem_singleton x))
    · intro he
      exact hj.ne (remove _ _ (Submodule.fg_span_singleton x) he)
