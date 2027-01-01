import OMAStatements.S_oeis_a185392_c2

open OMA.S_oeis_a185392_c2 Real Filter Topology
noncomputable section
private def E (n : ℕ) : ℝ := exp (harmonic n : ℝ)

private lemma base : 1.7785 * ((8 : ℝ) + 1/2 + 1/(8*8)) ≤ E 8 ∧
    E 8 ≤ 1.7824 * (8 + 1/2) := by
  have he : E 8 = exp (761/1120) ^ 4 := by
    unfold E
    rw [← exp_nat_mul]
    congr 1
    norm_num [harmonic_succ, harmonic_zero]
  rw [he]
  have hb := abs_le.mp (Real.exp_bound (x := 761/1120) (by norm_num) (n := 9) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  constructor
  · exact le_trans (b := (1.9728 : ℝ)^4) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  · exact le_trans (pow_le_pow_left₀ (exp_pos _).le (show exp (761/1120) ≤ 1.97285 by linarith) 4)
      (by norm_num)

private lemma stepE (n : ℕ) : E (n+1) = E n * exp (1 / (n+1 : ℝ)) := by
  unfold E
  rw [harmonic_succ]
  push_cast
  rw [exp_add, one_div]

private lemma factor_hi (x : ℝ) (hx : 0 ≤ x) :
    (x + 1/2) * exp (1 / (x+1)) ≤ x + 1 + 1/2 := by
  have h : 1 / (x+1) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (exp_lt_two_add_div_two_sub (by positivity) h).le (by positivity)) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  field_simp
  linarith

private lemma factor_lo (x : ℝ) (hx : 0 < x) :
    x + 1 + 1/2 + 1/(8*(x+1)) ≤
    (x + 1/2 + 1/(8*x)) * exp (1 / (x+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (quadratic_le_exp_of_nonneg (by positivity)) (by positivity))
  field_simp
  linarith

private lemma upper (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (h : E n ≤ a * (n + 1/2)) : E (n+1) ≤ a * (↑(n+1) + 1/2 : ℝ) := by
  rw [stepE]
  push_cast
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (factor_hi n (by positivity)) ha)

private lemma bounds (n : ℕ) (hn : 8 ≤ n) :
    1.7785 * ((n : ℝ) + 1/2 + 1/(8*n)) ≤ E n ∧ E n ≤ 1.7824 * (n + 1/2) := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast base
  | succ n hn ih =>
    refine ⟨?_, upper n _ (by norm_num) ih.2⟩
    rw [stepE]
    push_cast
    have hn' : 0 < n := by omega
    apply le_trans _ (mul_le_mul_of_nonneg_right ih.1 (exp_pos _).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (factor_lo n (by positivity)) (by norm_num)

private lemma coarse (n : ℕ) : (n : ℝ) + 1 ≤ E n ∧ E n ≤ 2 * (n + 1/2) := by
  induction n with
  | zero => norm_num [E, harmonic_zero]
  | succ n ih =>
    refine ⟨?_, upper n _ (by norm_num) ih.2⟩
    rw [stepE]
    push_cast
    apply le_trans _ (mul_le_mul ih.1 (add_one_le_exp _) (by positivity)
      (show 0 ≤ E n from (exp_pos _).le))
    field_simp
    linarith

private lemma increments (n : ℕ) : E n + 1 ≤ E (n+1) ∧ E (n+1) ≤ E n + 2 := by
  obtain ⟨hl, hu⟩ := coarse n
  rw [stepE]
  have hp : 0 ≤ E n := (exp_pos _).le
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp)
    field_simp
    linarith
  · have h := mul_le_mul_of_nonneg_right hu
      (sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ 1 / ((n : ℝ)+1))))
    linarith [factor_hi n (by positivity)]

private def C (n : ℕ) := ⌈E n⌉₊

private lemma jumps (n : ℕ) : C (n+1) = C n + 1 ∨ C (n+1) = C n + 2 := by
  have hc (k : ℕ) : E k ≤ (C k : ℝ) ∧ (C k : ℝ) < E k + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (exp_pos _).le⟩
  have h1 : C n < C (n+1) := by
    exact_mod_cast (show (C n : ℝ) < C (n+1) by linarith [hc n, hc (n+1), increments n])
  have h2 : C (n+1) < C n + 3 := by
    exact_mod_cast (show (C (n+1) : ℝ) < C n + 3 by linarith [hc n, hc (n+1), increments n])
  omega

private lemma gap_cases (n : ℕ) :
    (gap n = 2 ∧ C (n+2) = C (n+1) + 1) ∨
    (gap n = 3 ∧ C (n+2) = C (n+1) + 2) := by
  change ((n+2+C (n+2)-2) - (n+1+C (n+1)-2) = 2 ∧ _) ∨
    ((n+2+C (n+2)-2) - (n+1+C (n+1)-2) = 3 ∧ _)
  have h := jumps n
  have hnext : C (n+2) = C (n+1) + 1 ∨ C (n+2) = C (n+1) + 2 := jumps (n+1)
  omega

private lemma count_step (d n : ℕ) :
    countGap d (n+1) = countGap d n + if gap n = d then 1 else 0 := by
  unfold countGap
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

private lemma totals (n : ℕ) :
    C (n+1) = C 1 + n + countGap 3 n ∧ countGap 2 n + countGap 3 n = n := by
  induction n with
  | zero => simp [countGap]
  | succ n ih =>
    rw [count_step, count_step 2]
    rcases gap_cases n with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h] <;> rw [show n + 1 + 1 = n + 2 from rfl] <;> norm_num <;> omega

private def A := exp eulerMascheroniConstant

private lemma limE : Tendsto (fun n : ℕ => E n / n) atTop (𝓝 A) := by
  apply ((Real.continuous_exp.tendsto _).comp tendsto_harmonic_sub_log).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, E, exp_sub, exp_log (by positivity : 0 < (n : ℝ))]

private lemma small (a : ℝ) : Tendsto (fun n : ℕ => a / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma limitsA : 1.7785 ≤ A ∧ A ≤ 1.7824 := by
  constructor
  · apply ge_of_tendsto limE
    filter_upwards [eventually_ge_atTop 8] with n hn
    have hn' : 0 < n := by omega
    rw [le_div_iff₀ (by positivity)]
    linarith [(bounds n hn).1, show (0:ℝ) ≤ 1/(8*n : ℝ) by positivity]
  · have h := limE.sub (small 1)
    rw [sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop 8] with n hn
    have hn' : 0 < n := by omega
    change E n / n - 1 / (n : ℝ) ≤ _
    rw [← sub_div, div_le_iff₀ (by positivity)]
    linarith [(bounds n hn).2]

private lemma limC : Tendsto (fun n : ℕ => (C (n+1) : ℝ) / n) atTop (𝓝 A) := by
  have h := limE.add (small 3)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le limE h ?_ ?_
  · intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_trans (by linarith [(increments n).1] : E n ≤ E (n+1)) (Nat.le_ceil _)
  · intro n
    change (C (n+1) : ℝ) / n ≤ E n / n + 3 / n
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hceil : (C (n+1) : ℝ) < E (n+1) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith [(increments n).2]

private lemma limThree :
    Tendsto (fun n : ℕ => (countGap 3 n : ℝ) / n) atTop (𝓝 (A - 1)) := by
  have h := (limC.sub (small (C 1))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(totals n).1]
  push_cast
  field_simp
  ring

private lemma limTwo :
    Tendsto (fun n : ℕ => (countGap 2 n : ℝ) / n) atTop (𝓝 (2 - A)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub limThree
  rw [show 1 - (A - 1) = 2 - A by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : (countGap 2 n : ℝ) + countGap 3 n = n := by exact_mod_cast (totals n).2
  change 1 - (countGap 3 n : ℝ) / n = _
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a185392_c2.main := by
  have hp : 0 < 2 - A := by linarith [limitsA]
  refine ⟨fun i => (gap_cases i).imp And.left And.left, (A-1)/(2-A), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]
    linarith [limitsA]
  · rw [div_lt_iff₀ hp]
    linarith [limitsA]
  · apply (limThree.div limTwo hp.ne').congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (n : ℝ) ≠ 0) _ _
