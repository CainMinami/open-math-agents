import OMAStatements.S_mo_437442_c2

open OMA.S_mo_437442_c2 Real

private lemma prime_bound (p : Nat.Primes) : 2 ≤ (p : ℝ) := by
  exact_mod_cast p.prop.two_le

private lemma x_bounds (p : Nat.Primes) : 0 < x p ∧ x p ≤ 1 / 2 := by
  have hp := prime_bound p
  have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  unfold x
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by norm_num)
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith

private lemma lower (p : Nat.Primes) :
    x p + x p ^ 2 / 2 < -log (1 - x p) := by
  obtain ⟨hx, hb⟩ := x_bounds p
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x p| < 1 by rw [abs_of_pos hx]; linarith)
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith [show 0 < x p ^ 3 by positivity]

private lemma upper (p : Nat.Primes) :
    -log (1 - x p) - (x p + x p ^ 2 / 2) ≤ 2 * x p ^ 3 := by
  obtain ⟨hx, hb⟩ := x_bounds p
  have h := Real.abs_log_sub_add_sum_range_le
    (show |x p| < 1 by rw [abs_of_pos hx]; linarith) 2
  rw [abs_of_pos hx] at h
  norm_num [Finset.sum_range_succ] at h
  have h' : x p ^ 3 / (1 - x p) ≤ 2 * x p ^ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - x p)]
    nlinarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hx.le 3)]
  linarith [(abs_le.mp h).1]

private lemma majorant (p : Nat.Primes) :
    2 * x p ^ 3 * log (p : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 4 - 1 / 2 * 3 : ℝ) := by
  have hp := prime_bound p
  have hp' : 0 < (p : ℝ) := by linarith
  have hx : x p ≤ 1 / Real.sqrt (p : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    exact le_mul_of_one_le_left hp'.le (by linarith [Real.add_one_le_exp 1])
  calc
    _ ≤ 2 * (1 / Real.sqrt (p : ℝ)) ^ 3 * ((p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) := by
      have hlog := Real.log_le_rpow_div hp'.le (show (0 : ℝ) < 1 / 4 by norm_num)
      have hpos := (x_bounds p).1
      have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by linarith)
      gcongr
    _ = _ := by
      rw [Real.rpow_sub hp', Real.sqrt_eq_rpow,
        show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_mul_natCast hp'.le]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_437442_c2.main := by
  have hl (p : Nat.Primes) : 0 < log (p : ℝ) :=
    Real.log_pos (by linarith [prime_bound p])
  constructor
  · intro hs
    apply Nat.Primes.not_summable_one_div
    have h2 : 0 < log 2 := Real.log_pos (by norm_num)
    refine (hs.mul_left (2 * exp 1 / log 2)).of_nonneg_of_le (fun _ => by positivity) ?_
    intro p
    have hp := prime_bound p
    have hp' : 0 < (p : ℝ) := by linarith
    have hx : x p ^ 2 = 1 / (exp 1 * (p : ℝ)) := by
      rw [x, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    unfold term
    rw [← sub_mul]
    calc
      _ = (2 * exp 1 / log 2) * (x p ^ 2 / 2 * log 2) := by
        rw [hx]
        field_simp
      _ ≤ _ := by
        have h := lower p
        have hsub : x p ^ 2 / 2 ≤ -log (1 - x p) - x p := by linarith
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hsub hlog h2.le (le_trans (by positivity) hsub)) (by positivity)
  · let f := fun p : Nat.Primes => term p - (x p + x p ^ 2 / 2) * log (p : ℝ)
    have hf (p : Nat.Primes) : 0 < f p := by
      unfold f term
      rw [← sub_mul]
      exact mul_pos (sub_pos.mpr (lower p)) (hl p)
    have hs : Summable f := by
      refine Summable.of_norm_bounded ((Nat.Primes.summable_rpow.mpr
        (show (1 / 4 - 1 / 2 * 3 : ℝ) < -1 by norm_num)).mul_left 8) ?_
      intro p
      rw [Real.norm_eq_abs, abs_of_pos (hf p)]
      unfold f term
      rw [← sub_mul]
      exact (mul_le_mul_of_nonneg_right (upper p) (hl p).le).trans (majorant p)
    exact ⟨_, hs.tsum_pos (fun p => (hf p).le) ⟨2, Nat.prime_two⟩ (hf _), hs.hasSum⟩
