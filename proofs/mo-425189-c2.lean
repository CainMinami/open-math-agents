import OMAStatements.S_mo_425189_c2
open OMA.S_mo_425189_c2 Real Filter

private theorem terminal (n : ℕ) (hn : n ≠ 0) : area (X n) 0 (2 * π) = π := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have d (u : ℝ) : HasDerivAt (fun v : ℝ => (n : ℝ)^2 * v) ((n : ℝ)^2) u := by
    simpa using (hasDerivAt_id' u).const_mul ((n : ℝ)^2)
  have e : (fun u => ((X n u).1 - (X n 0).1) * deriv (fun v => (X n v).2) u -
      ((X n u).2 - (X n 0).2) * deriv (fun v => (X n v).1) u) =
      (fun u => 1 - cos ((n : ℝ)^2 * u)) := by
    funext u
    simp only [X, mul_zero, cos_zero, sin_zero, zero_div, sub_zero]
    rw [((d u).sin.div_const (n : ℝ)).deriv, ((d u).cos.div_const (n : ℝ)).deriv]
    field_simp
    nlinarith [sin_sq_add_cos_sq ((n : ℝ)^2 * u)]
  unfold area
  rw [e]
  have hd (u : ℝ) : HasDerivAt (fun v => v - sin ((n : ℝ)^2 * v) / (n : ℝ)^2)
      (1 - cos ((n : ℝ)^2 * u)) u := by
    have D := (hasDerivAt_id' u).sub ((d u).sin.div_const ((n : ℝ)^2))
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 h)] at D
    exact D
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs : sin ((n : ℝ)^2 * (2 * π)) = 0 := by
    convert sin_nat_mul_pi (n^2 * 2) using 2
    push_cast
    ring
  simp only [hs, mul_zero, sin_zero, zero_div, sub_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_425189_c2.main := by
  refine ⟨terminal, ?_⟩
  intro hc
  obtain ⟨n, hn, H⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hc 8 (by norm_num))).exists
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let τ : ℕ → ℝ := fun i => i * π / (n : ℝ)^2
  have hm : StrictMono τ := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr hij) pi_pos) (by positivity)
  have he : τ (2*n^2) = 2 * π := by
    unfold τ
    push_cast
    field_simp
  have small := (H _ τ (by simp [τ]) he hm).1
  have hx (i : ℕ) : X n (τ i) = ((-1 : ℝ)^i / n, 0) := by
    have ht : (n : ℝ)^2 * τ i = (i : ℝ) * π := by
      unfold τ
      field_simp
    simp [X, ht, cos_nat_mul_pi, sin_nat_mul_pi]
  have step (i : ℕ) : ‖X n (τ (i+1)) - X n (τ i)‖ ^ 2 = (2 / (n : ℝ))^2 := by
    rw [hx, hx, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, norm_zero, Real.norm_eq_abs,
      pow_succ (-1 : ℝ) i]
    rw [max_eq_left (abs_nonneg _), sq_abs]
    rw [show (-1 : ℝ)^i * -1 / n - (-1 : ℝ)^i / n = (-1)^i * (-(2 / (n : ℝ))) by ring,
      mul_pow, ← pow_mul, mul_comm i, pow_mul]
    norm_num
  simp_rw [step] at small
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at small
  push_cast at small
  field_simp at small
  nlinarith
