import OMAReductions.R_arxiv_2301_09804_R2

-- Step arxiv-2301.09804.R2.H1
-- Reduction by @Qwert-ly. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Fekete's lemma applied to u n = -log (f n), which is subadditive because f is
-- supermultiplicative (f n ≥ 1 for n ≥ 1 and f 0 ≤ 1) and bounded below by -log M per step.
-- Then f(n)^(1/n) = exp (-(u n / n)) tends to L = exp (-lim), so L > 0, and
-- lim ≤ u n / n gives f n ≤ L ^ n.

open Filter Topology

theorem OMA.solution : OMA.R_arxiv_2301_09804_R2.H1 := by
  intro f M hf1 hmul hM
  have hge : ∀ n, 1 ≤ n → 1 ≤ f n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hf1
      · calc 1 = 1 * 1 := rfl
          _ ≤ f k * f 1 := Nat.mul_le_mul (ih hk) hf1
          _ ≤ f (k + 1) := hmul k 1
  have hf0 : f 0 ≤ 1 := by
    have h := hmul 0 1
    simp only [zero_add] at h
    nlinarith
  have hM1 : 1 ≤ M := by
    have := hM 1
    rw [pow_one] at this
    omega
  set u : ℕ → ℝ := fun n => -Real.log (f n) with hu
  have hsub : Subadditive u := by
    intro m n
    simp only [hu]
    have hl0 : Real.log (f 0) ≤ 0 :=
      Real.log_nonpos (by positivity) (by exact_mod_cast hf0)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add]; linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [add_zero]; linarith
    have hpm : (0 : ℝ) < f m := by exact_mod_cast (hge m hm)
    have hpn : (0 : ℝ) < f n := by exact_mod_cast (hge n hn)
    have hle : Real.log ((f m : ℝ) * f n) ≤ Real.log (f (m + n)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmul m n)
    rw [Real.log_mul hpm.ne' hpn.ne'] at hle
    linarith
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, div_zero]; linarith
    have hpn : (0 : ℝ) < f n := by exact_mod_cast (hge n hn)
    have hlog : Real.log (f n) ≤ n * Real.log M := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpn (by exact_mod_cast hM n)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hu]
    rw [le_div_iff₀ hnpos]
    linarith
  have htend := hsub.tendsto_lim hbdd
  have hconv : Tendsto (fun n : ℕ => (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop
      (𝓝 (Real.exp (-hsub.lim))) := by
    have h2 : Tendsto (fun n : ℕ => Real.exp (-(u n / n))) atTop
        (𝓝 (Real.exp (-hsub.lim))) :=
      (Real.continuous_exp.tendsto _).comp htend.neg
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpn : (0 : ℝ) < f n := by exact_mod_cast (hge n hn)
    simp only [hu]
    rw [Real.rpow_def_of_pos hpn]
    congr 1
    ring
  have hL := hconv.limUnder_eq
  show 0 < limUnder atTop (fun n : ℕ => (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ∧
    ∀ n, (f n : ℝ) ≤ (limUnder atTop (fun n : ℕ => (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))) ^ n
  rw [hL]
  refine ⟨Real.exp_pos _, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]; exact_mod_cast hf0
  have hpn : (0 : ℝ) < f n := by exact_mod_cast (hge n hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := hsub.lim_le_div hbdd (Nat.pos_iff_ne_zero.mp hn)
  simp only [hu] at hl
  rw [le_div_iff₀ hnpos] at hl
  rw [← Real.exp_nat_mul]
  exact (Real.log_le_iff_le_exp hpn).mp (by linarith)
