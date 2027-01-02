import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

/-
# Four-Runner Lonely Runner Theorem (Betke-Wills 1972)

Proves the four-runner case (`H1`: `k = 3` strictly increasing positive real speeds
`0 < v 0 < v 1 < v 2` with gap `1 / 4`).

Proof: Rescale time by `s = t * v 0`, setting `u = v 1 / v 0 > 1` and `w = v 2 / v 0 > u`.
An elementary 6-case cover of `1 < u < w` exhibits a solution `s ∈ [1/4, 3/4]` via either
an explicit rational witness (`1/4`, `3/4`, `5/(4w)`, `11/(4w)`) or `exists_good_in_interval_r4`
on a subinterval of `[1/4, 3/4] ∩ G_u` of length `≥ 1 / (2w)`.
-/

open LonelyRunnerConjecture
open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4

private lemma solve_four_rescaled {u w : ℝ} (hu : 1 < u) (huw : u < w) :
    ∃ s : ℝ, 0 ≤ s ∧
      dist ((s : ℝ) : UnitAddCircle) 0 ≥ 1 / 4 ∧
      dist ((s * u : ℝ) : UnitAddCircle) 0 ≥ 1 / 4 ∧
      dist ((s * w : ℝ) : UnitAddCircle) 0 ≥ 1 / 4 := by
  have hw0 : 0 < w := by linarith
  have hu0 : 0 < u := by linarith
  -- Case 1: w ≤ 3 => s = 1 / 4 works directly
  by_cases hw3 : w ≤ 3
  · refine ⟨1 / 4, by norm_num, ?_, ?_, ?_⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by norm_num) (by norm_num)
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
  push Not at hw3
  -- Case 2: 3 ≤ u => [u/4, 3u/4] has length ≥ 3/2, contains [m + 1/4, m + 3/4]
  by_cases hu3 : 3 ≤ u
  · let m : ℤ := ⌈u / 4 - 1 / 4⌉
    have hm_lo : u / 4 - 1 / 4 ≤ (m : ℝ) := Int.le_ceil _
    have hm_hi : (m : ℝ) < u / 4 - 1 / 4 + 1 := Int.ceil_lt_add_one _
    let a : ℝ := ((m : ℝ) + 1 / 4) / u
    let b : ℝ := ((m : ℝ) + 3 / 4) / u
    have ha_ge : 1 / 4 ≤ a := by rw [le_div_iff₀ hu0]; linarith
    have hb_le : b ≤ 3 / 4 := by rw [div_le_iff₀ hu0]; linarith
    have hlen : 2 * (1 / 4 : ℝ) ≤ w * (b - a) := by
      have hba : b - a = 1 / (2 * u) := by dsimp only [a, b]; field_simp; ring
      rw [hba, show w * (1 / (2 * u)) = w / (2 * u) by ring, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨s, hsa, hsb, hsw⟩ :=
      exists_good_in_interval_r4 hw0 (by norm_num) (by norm_num) hlen
    refine ⟨s, by linarith, ?_, ?_, hsw⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
    · have hlo : (m : ℝ) + 1 / 4 ≤ s * u := by
        have := mul_le_mul_of_nonneg_right hsa hu0.le
        have ha_mul : a * u = (m : ℝ) + 1 / 4 := div_mul_cancel₀ _ hu0.ne'
        linarith
      have hhi : s * u ≤ (m : ℝ) + (1 - 1 / 4) := by
        have := mul_le_mul_of_nonneg_right hsb hu0.le
        have hb_mul : b * u = (m : ℝ) + 3 / 4 := div_mul_cancel₀ _ hu0.ne'
        linarith
      exact dist_coe_zero_ge_of_Icc_r4 m hlo hhi
  push Not at hu3
  -- Case 3: 7 / 3 ≤ u < 3 => J2 = [5/(4u), 7/(4u)] ⊆ [1/4, 3/4] has length 1/(2u) > 1/(2w)
  by_cases hu73 : 7 / 3 ≤ u
  · let a : ℝ := 5 / (4 * u)
    let b : ℝ := 7 / (4 * u)
    have ha_ge : 1 / 4 ≤ a := by rw [le_div_iff₀ (by positivity)]; linarith
    have hb_le : b ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hlen : 2 * (1 / 4 : ℝ) ≤ w * (b - a) := by
      have hba : b - a = 1 / (2 * u) := by dsimp only [a, b]; field_simp; ring
      rw [hba, show w * (1 / (2 * u)) = w / (2 * u) by ring, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨s, hsa, hsb, hsw⟩ :=
      exists_good_in_interval_r4 hw0 (by norm_num) (by norm_num) hlen
    refine ⟨s, by linarith, ?_, ?_, hsw⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
    · have hlo : ((1 : ℤ) : ℝ) + 1 / 4 ≤ s * u := by
        push_cast
        have := mul_le_mul_of_nonneg_right hsa hu0.le
        have ha_mul : a * u = 5 / 4 := by dsimp only [a]; field_simp
        linarith
      have hhi : s * u ≤ ((1 : ℤ) : ℝ) + (1 - 1 / 4) := by
        push_cast
        have := mul_le_mul_of_nonneg_right hsb hu0.le
        have hb_mul : b * u = 7 / 4 := by dsimp only [b]; field_simp
        linarith
      exact dist_coe_zero_ge_of_Icc_r4 1 hlo hhi
  push Not at hu73
  -- Case 4: w > 5 (with 1 < u < 7/3) => either J1 = [1/4, 3/(4u)] (u ≤ 2) or J2 = [5/(4u), 3/4] (u > 2)
  by_cases hw5 : 5 < w
  · by_cases hu2 : u ≤ 2
    · let a : ℝ := 1 / 4
      let b : ℝ := 3 / (4 * u)
      have ha_eq : a = 1 / 4 := rfl
      have hb_le : b ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hlen : 2 * (1 / 4 : ℝ) ≤ w * (b - a) := by
        have hba : b - a = (3 - u) / (4 * u) := by dsimp only [a, b]; field_simp
        rw [hba, show w * ((3 - u) / (4 * u)) = w * (3 - u) / (4 * u) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      obtain ⟨s, hsa, hsb, hsw⟩ :=
        exists_good_in_interval_r4 hw0 (by norm_num) (by norm_num) hlen
      have hsa' : (1 / 4 : ℝ) ≤ s := hsa
      refine ⟨s, by linarith, ?_, ?_, hsw⟩
      · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
      · have hlo : ((0 : ℤ) : ℝ) + 1 / 4 ≤ s * u := by push_cast; nlinarith
        have hhi : s * u ≤ ((0 : ℤ) : ℝ) + (1 - 1 / 4) := by
          push_cast
          have := mul_le_mul_of_nonneg_right hsb hu0.le
          have hb_mul : b * u = 3 / 4 := by dsimp only [b]; field_simp
          linarith
        exact dist_coe_zero_ge_of_Icc_r4 0 hlo hhi
    · push Not at hu2
      let a : ℝ := 5 / (4 * u)
      let b : ℝ := 3 / 4
      have ha_ge : 1 / 4 ≤ a := by rw [le_div_iff₀ (by positivity)]; linarith
      have hlen : 2 * (1 / 4 : ℝ) ≤ w * (b - a) := by
        have hba : b - a = (3 * u - 5) / (4 * u) := by dsimp only [a, b]; field_simp
        rw [hba, show w * ((3 * u - 5) / (4 * u)) = w * (3 * u - 5) / (4 * u) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      obtain ⟨s, hsa, hsb, hsw⟩ :=
        exists_good_in_interval_r4 hw0 (by norm_num) (by norm_num) hlen
      have hsb' : s ≤ (3 / 4 : ℝ) := hsb
      refine ⟨s, by linarith, ?_, ?_, hsw⟩
      · exact dist_coe_zero_ge_of_Icc_r4 0 (by push_cast; linarith) (by push_cast; linarith)
      · have hlo : ((1 : ℤ) : ℝ) + 1 / 4 ≤ s * u := by
          push_cast
          have := mul_le_mul_of_nonneg_right hsa hu0.le
          have ha_mul : a * u = 5 / 4 := by dsimp only [a]; field_simp
          linarith
        have hhi : s * u ≤ ((1 : ℤ) : ℝ) + (1 - 1 / 4) := by push_cast; nlinarith
        exact dist_coe_zero_ge_of_Icc_r4 1 hlo hhi
  push Not at hw5
  -- Case 5: 3 < w ≤ 5 and 5 * u ≤ 3 * w => s = 5 / (4 * w)
  by_cases h5u : 5 * u ≤ 3 * w
  · let s : ℝ := 5 / (4 * w)
    refine ⟨s, by positivity, ?_, ?_, ?_⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0
        (by push_cast; dsimp only [s]; rw [le_div_iff₀ (by positivity)]; linarith)
        (by push_cast; dsimp only [s]; rw [div_le_iff₀ (by positivity)]; linarith)
    · have hsu : s * u = 5 * u / (4 * w) := by dsimp only [s]; ring
      exact dist_coe_zero_ge_of_Icc_r4 0
        (by push_cast; rw [hsu, le_div_iff₀ (by positivity)]; linarith)
        (by push_cast; rw [hsu, div_le_iff₀ (by positivity)]; linarith)
    · have hsw : s * w = 5 / 4 := by dsimp only [s]; field_simp
      exact dist_coe_zero_ge_of_Icc_r4 1 (by push_cast; linarith) (by push_cast; linarith)
  push Not at h5u
  -- Case 6: 3 < w ≤ 5, 3 * w < 5 * u, u < 7 / 3 => either s = 3/4 (w ≤ 11/3) or s = 11/(4w)
  by_cases hw11 : w ≤ 11 / 3
  · refine ⟨3 / 4, by norm_num, ?_, ?_, ?_⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0 (by norm_num) (by norm_num)
    · exact dist_coe_zero_ge_of_Icc_r4 1 (by push_cast; linarith) (by push_cast; linarith)
    · exact dist_coe_zero_ge_of_Icc_r4 2 (by push_cast; linarith) (by push_cast; linarith)
  · push Not at hw11
    let s : ℝ := 11 / (4 * w)
    refine ⟨s, by positivity, ?_, ?_, ?_⟩
    · exact dist_coe_zero_ge_of_Icc_r4 0
        (by push_cast; dsimp only [s]; rw [le_div_iff₀ (by positivity)]; linarith)
        (by push_cast; dsimp only [s]; rw [div_le_iff₀ (by positivity)]; linarith)
    · have hsu : s * u = 11 * u / (4 * w) := by dsimp only [s]; ring
      exact dist_coe_zero_ge_of_Icc_r4 1
        (by push_cast; rw [hsu, le_div_iff₀ (by positivity)]; linarith)
        (by push_cast; rw [hsu, div_le_iff₀ (by positivity)]; linarith)
    · have hsw : s * w = 11 / 4 := by dsimp only [s]; field_simp
      exact dist_coe_zero_ge_of_Icc_r4 2 (by push_cast; linarith) (by push_cast; linarith)

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R4.H1 := by
  intro v hpos hmono
  have hv0 : 0 < v 0 := hpos 0
  have hv1 : 0 < v 1 := hpos 1
  have hv2 : 0 < v 2 := hpos 2
  have h01 : v 0 < v 1 := hmono (by decide : (0 : Fin 3) < 1)
  have h12 : v 1 < v 2 := hmono (by decide : (1 : Fin 3) < 2)
  let u : ℝ := v 1 / v 0
  let w : ℝ := v 2 / v 0
  have hu : 1 < u := by dsimp only [u]; rw [one_lt_div hv0]; exact h01
  have huw : u < w := by dsimp only [u, w]; exact div_lt_div_of_pos_right h12 hv0
  obtain ⟨s, hs0, hs_v0, hs_v1, hs_v2⟩ := solve_four_rescaled hu huw
  refine ⟨s / v 0, div_nonneg hs0 hv0.le, fun i => ?_⟩
  fin_cases i
  · have hmul : s / v 0 * v 0 = s := div_mul_cancel₀ s hv0.ne'
    simpa [hmul] using hs_v0
  · have hmul : s / v 0 * v 1 = s * u := by dsimp only [u]; ring
    simpa [hmul] using hs_v1
  · have hmul : s / v 0 * v 2 = s * w := by dsimp only [w]; ring
    simpa [hmul] using hs_v2
