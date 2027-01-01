import OMAReductions.R_oeis_a020481_R1

open Filter Real

private lemma sqrtCast (n : ℕ) : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' n

theorem OMA.solution : OMA.R_oeis_a020481_R1.H4 := by
  intro δ hδ
  have hb : 0 < log 2 := log_pos (by norm_num)
  have hl := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/4)).bound
    (show 0 < δ * log 2 / 32 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 2] with n he hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have hpos : 0 < log n := hb.trans_le hlog
  let t := √(√(n : ℝ))
  have ht : 1 ≤ t := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    norm_num
    linarith
  have ht2 : t^2 = √(n : ℝ) := sq_sqrt (sqrt_nonneg _)
  have ht4 : (n:ℝ) ^ (1/4 : ℝ) = t := by
    unfold t
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    norm_num
  have hc : log n ^ 3 ≤ δ * log 2 / 32 * t := by
    simpa only [Real.norm_eq_abs, Real.rpow_ofNat, ht4,
      abs_of_nonneg (by positivity : 0 ≤ log n ^ 3), abs_of_nonneg (by linarith : 0 ≤ t)] using he
  have hL : log ((2*n : ℕ) : ℝ) ≤ 2 * log n := by
    push_cast
    rw [log_mul (by norm_num) hp.ne']
    linarith
  have hB : (Nat.log 2 (2*n) : ℝ) ≤ 2 * log n / log 2 := by
    have H := Real.natLog_le_logb (2*n) 2
    rw [Real.logb, Nat.cast_ofNat] at H
    exact H.trans (div_le_div_of_nonneg_right hL hb.le)
  have hA : (Nat.log 2 n.sqrt : ℝ) ≤ 2 * log n / log 2 := by
    refine le_trans ?_ hB
    exact_mod_cast Nat.log_mono_right ((Nat.sqrt_le_self n).trans (by omega : n ≤ 2*n))
  have hs : (n.sqrt.sqrt : ℝ) ≤ t :=
    (sqrtCast _).trans (Real.sqrt_le_sqrt (sqrtCast n))
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ (t * (2 * log n / log 2) + t * (2 * log n / log 2)) * (2 * log n)^2 := by
      have hh := hB.trans (le_mul_of_one_le_left (by positivity) ht)
      have := log_natCast_nonneg (2*n)
      gcongr
    _ = (16 * t / log 2) * log n ^ 3 := by ring
    _ ≤ (16 * t / log 2) * (δ * log 2 / 32 * t) := by gcongr
    _ = δ * √(n : ℝ) / 2 := by rw [← ht2]; field_simp; ring
    _ < _ := half_lt_self (by positivity)

