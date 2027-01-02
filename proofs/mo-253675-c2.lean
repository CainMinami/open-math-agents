import OMAStatements.S_mo_253675_c2

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253675_c2.main) := by
  intro h
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let S : Set ℝ := insert 0 (Set.range a)
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hS_compact : IsCompact S := ha_tendsto.isCompact_insert_range
  have hS_dim : dimH S = 0 := ((Set.countable_range a).insert 0).dimH_zero
  obtain ⟨C, hC, δ, hδ, hε⟩ := h S hS_compact hS_dim
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max C 1) (1 / δ))
  have hN_C : C < (N : ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hN)
  have hN_1 : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hN)
  have hN_δ : 1 / δ < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let ε : ℝ := ((N : ℝ) ^ 2)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt_δ : ε < δ := by
    have h1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hδ] at hN_δ
      linarith
    have h2 : ε ≤ 1 / (N : ℝ) := by
      rw [one_div]
      exact inv_anti₀ hN_pos (by nlinarith)
    linarith
  have hvol := hε ε hε_pos hε_lt_δ
  have hsub : Set.Icc (0 : ℝ) ((N : ℝ)⁻¹) ⊆ {x : ℝ | ∃ y ∈ S, dist x y < ε} := by
    rintro x ⟨hx0, hxN⟩
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact ⟨0, Set.mem_insert 0 _, by simpa using hε_pos⟩
    · let k : ℕ := ⌊x⁻¹⌋₊
      have hk_ge : (N : ℝ) ≤ (k : ℝ) := by
        have hN_le : (N : ℝ) ≤ x⁻¹ := by
          rw [le_inv_comm₀ hN_pos hxpos]
          exact hxN
        exact_mod_cast Nat.le_floor hN_le
      have hk_pos : 0 < k := by
        have : (1 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
      have hk_le_inv : (k : ℝ) ≤ x⁻¹ := Nat.floor_le (by positivity)
      have hinv_lt : x⁻¹ < (k : ℝ) + 1 := Nat.lt_floor_add_one x⁻¹
      have hx_le : x ≤ ((k : ℝ))⁻¹ := by
        rw [← inv_inv x]
        exact inv_anti₀ (by positivity) hk_le_inv
      have hx_gt : ((k : ℝ) + 1)⁻¹ < x := by
        rw [← inv_inv x]
        exact inv_strictAnti₀ (by positivity) hinv_lt
      refine ⟨a (k - 1), Set.mem_insert_of_mem 0 ⟨k - 1, rfl⟩, ?_⟩
      have ha_eq : a (k - 1) = ((k : ℝ))⁻¹ := by
        simp only [a]
        have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
          ring
        rw [hk1]
      rw [ha_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
      have hdiff : ((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
        field_simp
        ring
      have hlt_eps : ((k : ℝ) * ((k : ℝ) + 1))⁻¹ < ε := by
        apply inv_strictAnti₀ (by positivity)
        nlinarith
      linarith
  have hle : volume (Set.Icc (0 : ℝ) ((N : ℝ)⁻¹)) ≤ ENNReal.ofReal (C * ε) :=
    (measure_mono hsub).trans hvol
  rw [Real.volume_Icc, sub_zero] at hle
  have hreal : (N : ℝ)⁻¹ ≤ C * ε :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hC_ge : (N : ℝ) ≤ C := by
    have : (N : ℝ)⁻¹ ≤ C * ((N : ℝ) ^ 2)⁻¹ := hreal
    have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ (N : ℝ) ^ 2 by positivity)
    field_simp at hmul
    linarith
  linarith
