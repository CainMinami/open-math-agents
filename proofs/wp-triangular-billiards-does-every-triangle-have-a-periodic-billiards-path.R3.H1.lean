import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R3

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path Set

theorem OMA.solution :
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R3.H1 := by
  intro u U N p q x a y b t hu hN hNu ⟨c, hU⟩ hp hq ha hb h1 h2 hmin
  have hUN : inner ℝ U N = (0:ℝ) := by
    rw [hU, inner_smul_left, real_inner_comm, hNu]; simp
  -- flipping the normal component preserves the norm
  have flip : ∀ α β : ℝ, ‖α • U - β • N‖ = ‖α • U + β • N‖ := by
    intro α β
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real]
    simp [inner_smul_left, inner_smul_right, hUN]
  have hab : 0 < a + b := by linarith
  set ts := (b*x+a*y)/(a+b) with hts
  have htsI : ts ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg h1 hab.le
    · rw [div_le_one hab]; exact h2
  have key := hmin ts htsI
  set D : Plane := (y - x) • U + (a + b) • N with hD
  have e1 : ts • U - p = (ts - x) • U - a • N := by rw [hp]; module
  have e2 : q - ts • U = (b / (a+b)) • D := by
    rw [hq, hD]
    have : y - ts = b / (a+b) * (y - x) := by rw [hts]; field_simp; ring
    calc y • U + b • N - ts • U = (y - ts) • U + b • N := by module
      _ = (b / (a+b)) • ((y - x) • U + (a + b) • N) := by
          rw [this, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hab.ne']
  have e3 : (ts - x) • U + a • N = (a / (a+b)) • D := by
    rw [hD]
    have : ts - x = a / (a+b) * (y - x) := by rw [hts]; field_simp; ring
    rw [this, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hab.ne']
  have fts : ‖ts • U - p‖ + ‖q - ts • U‖ = ‖D‖ := by
    rw [e1, flip, e3, e2, norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hab.le),
      Real.norm_of_nonneg (div_nonneg hb.le hab.le), ← add_mul, ← add_div, div_self hab.ne', one_mul]
  set w1 : Plane := (t - x) • U + a • N with hw1
  set w2 : Plane := (y - t) • U + b • N with hw2
  have ew1 : ‖t • U - p‖ = ‖w1‖ := by
    rw [hp, hw1, ← flip]; congr 1; module
  have ew2 : q - t • U = w2 := by rw [hq, hw2]; module
  have hsum : w1 + w2 = D := by rw [hw1, hw2, hD]; module
  have heq : ‖w1 + w2‖ = ‖w1‖ + ‖w2‖ := by
    apply le_antisymm (norm_add_le _ _)
    rw [hsum, ← fts, ← ew1, ← ew2]; exact key
  have hray : SameRay ℝ w1 w2 := sameRay_iff_norm_add.mpr heq
  have hNN : inner ℝ N N ≠ (0:ℝ) := inner_self_ne_zero.mpr hN
  have hw1ne : w1 ≠ 0 := by
    intro h
    have : inner ℝ w1 N = a * inner ℝ N N := by
      rw [hw1, inner_add_left, inner_smul_left, inner_smul_left, hUN]; simp
    rw [h, inner_zero_left] at this
    exact hNN (by
      have := mul_eq_zero.mp this.symm
      rcases this with h' | h'
      · exact absurd h' ha.ne'
      · exact h')
  have hw2ne : w2 ≠ 0 := by
    intro h
    have : inner ℝ w2 N = b * inner ℝ N N := by
      rw [hw2, inner_add_left, inner_smul_left, inner_smul_left, hUN]; simp
    rw [h, inner_zero_left] at this
    exact hNN (by
      have := mul_eq_zero.mp this.symm
      rcases this with h' | h'
      · exact absurd h' hb.ne'
      · exact h')
  obtain ⟨r, hr, hrw⟩ := hray.exists_pos_left hw1ne hw2ne
  refine ⟨r, hr, ?_⟩
  have hrefl : reflectDir u (t • U - p) = w1 := by
    have huu : inner ℝ u u ≠ (0:ℝ) := inner_self_ne_zero.mpr hu
    have hin : inner ℝ (t • U - p) u = (t - x) * c * inner ℝ u u := by
      rw [hp, hU]
      simp only [inner_sub_left, inner_add_left, inner_smul_left, hNu]
      simp; ring
    unfold reflectDir
    rw [hin, show 2 * ((t - x) * c * inner ℝ u u) / inner ℝ u u = 2 * (t - x) * c by
      field_simp]
    rw [hw1, hp, hU]; module
  rw [hrefl, ew2, hrw]

