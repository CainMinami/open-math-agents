import OMAStatements.S_mo_257647_c2

theorem OMA.solution : type_of% @OMA.S_mo_257647_c2.main := by
  intro c f hc _ hf hm x
  obtain ⟨w, t, hw, ht⟩ := hm
  have hmass : HasSum w (c 0) := by simpa using ht 0
  let a (n : ℕ) := (-1 : ℝ)^n * x^(2*n) / (2*n).factorial
  let b (n : ℕ) := (-1 : ℝ)^n * c n * x^(2*n)
  let F (n k : ℕ) := w k * t k ^ (2*n) * a n
  have he (n : ℕ) : c n * (2*n).factorial * a n = b n := by
    have hp : ((2*n).factorial : ℝ) ≠ 0 := by positivity
    dsimp [a, b]
    field_simp
  have hr (n : ℕ) : HasSum (F n) (b n) := by
    rw [← he]
    exact (ht n).mul_right (a n)
  have hn (n : ℕ) : HasSum (fun k => ‖F n k‖) ‖b n‖ := by
    rw [← he]
    have hp : 0 ≤ c n * (2*n).factorial := mul_nonneg (hc n) (by positivity)
    have hq (k : ℕ) : 0 ≤ w k * t k ^ (2*n) :=
      mul_nonneg (hw k) (Even.pow_nonneg (even_two_mul n) _)
    have eq (k : ℕ) : ‖F n k‖ = w k * t k ^ (2*n) * ‖a n‖ := by
      unfold F
      rw [norm_mul, Real.norm_of_nonneg (hq k)]
    simp_rw [eq]
    rw [norm_mul, Real.norm_of_nonneg hp]
    exact (ht n).mul_right _
  have hx : HasSum (fun n => (b n : ℂ)) (f x) := by
    simpa [b] using hf x
  have hb : Summable (fun n => ‖b n‖) := by
    simpa only [Complex.norm_real] using hx.summable.norm
  have hs : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun p => norm_nonneg _)).2 ⟨fun n =>
      (hn n).summable, ?_⟩
    exact hb.congr fun n => (hn n).tsum_eq.symm
  have hcol (k : ℕ) : HasSum (fun n => F n k) (w k * Real.cos (t k * x)) := by
    have eq : (fun n => F n k) = fun n : ℕ =>
        w k * ((-1 : ℝ)^n * (t k * x)^(2*n) / (2*n).factorial) := by
      funext n
      dsimp [F, a]
      rw [mul_pow (t k) x]
      ring
    rw [eq]
    exact (Real.hasSum_cos (t k * x)).mul_left (w k)
  have hid : f x = ((∑' k, w k * Real.cos (t k * x) : ℝ) : ℂ) := by
    have hy := hb.of_norm.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    have hz : f x = ((∑' n, b n : ℝ) : ℂ) := hx.unique hy
    rw [hz]
    congr 1
    calc
      _ = ∑' n, ∑' k, F n k := tsum_congr fun n => (hr n).tsum_eq.symm
      _ = ∑' k, ∑' n, F n k := hs.tsum_comm.symm
      _ = _ := tsum_congr fun k => (hcol k).tsum_eq
  rw [hid, Complex.norm_real]
  have hle (k : ℕ) : ‖w k * Real.cos (t k * x)‖ ≤ w k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
    exact mul_le_of_le_one_right (hw k) (Real.abs_cos_le_one _)
  have hsum := hmass.summable.of_nonneg_of_le (fun k => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hle hmass.summable).trans_eq hmass.tsum_eq)
