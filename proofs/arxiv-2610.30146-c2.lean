import OMAStatements.S_arxiv_2610_30146_c2

open OMA.S_arxiv_2610_30146_c2 Set

/-! The witness is the linear generator at ratio 2; the divergence comes from the geometric factor
2 k with k the slope of the measured step map of the perturbed sweep. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30146_c2.main := by
  intro d hd
  set l : ℝ := min d (1 / 12) with hl
  have hl0 : 0 < l := lt_min hd (by norm_num)
  have hl1 : l ≤ 1 / 12 := min_le_right _ _
  have hld : l ≤ d := min_le_left _ _
  set k : ℝ := (1 / 3 + l) / (2 / 3 - l) with hk
  have hden : (0:ℝ) < 2 / 3 - l := by linarith
  have hne : (2 / 3 - l : ℝ) ≠ 0 := hden.ne'
  have hk0 : 0 < k := div_pos (by linarith) hden
  refine ⟨fun x => x, fun u => u / 3, fun u => u * (1 / 3 + l), fun x => x * k,
    2, 1, 2 / 3 - l, 2 / 3 - l, ⟨contDiff_id, fun x => rfl, fun x => by
      rw [deriv_id'']; norm_num⟩, by norm_num, by norm_num, by linarith, ⟨by linarith, le_rfl⟩,
    by linarith, by linarith, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    exact ⟨⟨by linarith [hu.1], by linarith [hu.1]⟩, by ring⟩
  · intro u hu
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.1]⟩
  · intro s hs
    have hu0 : (0:ℝ) ≤ s / (2 / 3 - l) := div_nonneg hs.1 hden.le
    have hu1 : s / (2 / 3 - l) ≤ 1 := by rw [div_le_one hden]; exact hs.2
    have hus : s / (2 / 3 - l) * (2 / 3 - l) = s := div_mul_cancel₀ s hden.ne'
    have hkd : (2 / 3 - l) * k = 1 / 3 + l := by
      rw [hk, mul_comm, div_mul_cancel₀ _ hne]
    have hle : s / (2 / 3 - l) * (1 / 3 + l) ≤ s / (2 / 3 - l) * (2 / 3 - l) :=
      mul_le_mul_of_nonneg_left (by linarith) hu0
    have hsub : s / (2 / 3 - l) - s / (2 / 3 - l) * (1 / 3 + l)
        = s / (2 / 3 - l) * (2 / 3 - l) := by ring
    refine ⟨s / (2 / 3 - l), ⟨hu0, hu1⟩, ?_, ?_⟩
    · rw [max_eq_right (by rw [hsub]; exact hle), hsub, hus]
    · rw [min_eq_left (by rw [hsub]; exact hle)]
      show s * k = s / (2 / 3 - l) * (1 / 3 + l)
      rw [hk]; ring
  · intro u hu
    have h1 : u * (1 / 3 + l) - u / 3 = u * l := by ring
    rw [h1, abs_of_nonneg (by nlinarith [hu.1])]
    nlinarith [hu.1, hu.2]
  · have hiter : ∀ n : ℕ, ((fun x : ℝ => x * k)^[n]) (2 / 3 - l) = k ^ n * (2 / 3 - l) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih]; ring
    have h2k : (1:ℝ) < 2 * k := by
      have hkd2 : k * (2 / 3 - l) = 1 / 3 + l := by rw [hk, div_mul_cancel₀ _ hne]
      have hdiff : (2 * k - 1) * (2 / 3 - l) = 3 * l := by
        rw [sub_mul, one_mul, mul_assoc, hkd2]; ring
      nlinarith [hden, hl0]
    have key : ∀ n : ℕ, |(max (2:ℝ) 2⁻¹) ^ n * (((fun x : ℝ => x * k)^[n]) (2 / 3 - l))
        - (2 / 3 - l) / deriv (fun x : ℝ => x) 0| = (2 * k) ^ n * (2 / 3 - l) - (2 / 3 - l) := by
      intro n
      rw [hiter, deriv_id'']
      have hmax : max (2:ℝ) 2⁻¹ = 2 := by norm_num
      rw [hmax]
      have he : (2:ℝ) ^ n * (k ^ n * (2 / 3 - l)) = (2 * k) ^ n * (2 / 3 - l) := by
        rw [mul_pow]; ring
      rw [he, div_one, abs_of_nonneg]
      have h1 : (1:ℝ) ≤ (2 * k) ^ n := one_le_pow₀ h2k.le
      nlinarith
    refine Filter.Tendsto.congr (fun n => (key n).symm) ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop_atTop_of_one_lt h2k).atTop_mul_const (by linarith))

