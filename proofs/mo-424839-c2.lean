import OMAStatements.S_mo_424839_c2

open OMA.S_mo_424839_c2

theorem OMA.solution : type_of% @OMA.S_mo_424839_c2.main := by
  intro K _ σ
  rw [← iInf_valuationSubring_superset]
  constructor
  · rintro ⟨Γ, _, v, ⟨x, hx, hne⟩, hiso⟩ hall
    have hs : ratios σ ⊆ v.valuationSubring.toSubring := by
      rintro _ ⟨a, ha, rfl⟩
      change v (σ a / a) ≤ 1
      rw [v.map_div, hiso, div_self (v.ne_zero_iff.mpr ha)]
    have htop : (⊤ : Subring K) ≤ v.valuationSubring.toSubring := by
      rw [← hall]
      exact iInf_le_of_le ⟨v.valuationSubring, hs⟩ le_rfl
    have h (a : K) : v a ≤ 1 := htop (Subring.mem_top a)
    exact hne (le_antisymm (h x) ((v.one_le_val_iff hx).mpr (h _)))
  · intro h
    obtain ⟨V, hs, a, ha⟩ : ∃ V : ValuationSubring K,
        ratios σ ⊆ V.toSubring ∧ ∃ a : K, a ∉ V := by
      by_contra! hn
      apply h
      exact top_unique (le_iInf fun V x _ => hn V.1 V.2 x)
    refine ⟨_, inferInstance, V.valuation, ⟨a, ?_, ?_⟩, ?_⟩
    · exact fun e => ha (e.symm ▸ V.zero_mem)
    · exact fun e => ha ((V.valuation_le_one_iff a).mp e.le)
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      have hle (y : K) (hy : y ≠ 0) : V.valuation (σ y / y) ≤ 1 :=
        (V.valuation_le_one_iff _).mpr (hs ⟨y, hy, rfl⟩)
      have h₁ := hle x hx
      have h₂ := hle x⁻¹ (inv_ne_zero hx)
      rw [map_inv₀, inv_div_inv] at h₂
      rw [V.valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr hx)] at h₁
      rw [V.valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr
        (by simpa using hx))] at h₂
      exact le_antisymm h₁ h₂
