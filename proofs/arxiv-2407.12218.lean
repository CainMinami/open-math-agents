import OMAStatements.S_arxiv_2407_12218

section

open Filter Finset
open scoped Topology
open OMA.S_arxiv_2407_12218

private lemma catMono : Monotone catalan := monotone_nat_of_le_succ fun n => by
  rw [catalan_succ]
  simpa using single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i)) (by simp) (mem_univ (Fin.last n))

private lemma catPos (m : ℕ) : (0:ℝ) < catalan m :=
  Nat.cast_pos.2 ((by simp : 0 < catalan 0).trans_le (catMono m.zero_le))

private lemma catLimit (k : ℕ) :
    Tendsto (fun n : ℕ => (catalan (n-k+1) : ℝ) / catalan (n+1)) atTop (𝓝 ((1/4)^k)) := by
  have q : Tendsto (fun m : ℕ => (catalan m : ℝ) / catalan (m+1)) atTop (𝓝 (1/4)) := by
    refine (tendsto_add_mul_div_add_mul_atTop_nhds (2:ℝ) 2 1 four_ne_zero).congr fun m => ?_
    rw [div_eq_div_iff (by positivity) (catPos _).ne']
    have h := Nat.succ_mul_centralBinom_succ m
    simp only [← succ_mul_catalan_eq_centralBinom] at h
    rify at h
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := ℝ) m)
    linear_combination h
  induction k with
  | zero => simp [(catPos _).ne']
  | succ k ih =>
    rw [pow_succ']
    apply ((q.comp (tendsto_sub_atTop_nat k)).mul ih).congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Function.comp_apply, div_mul_div_cancel₀ (catPos _).ne', show n-(k+1)+1 = n-k by omega]

private lemma deltaLimit (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.cos (t / Real.sqrt (jumpVariance n) / 2)-2))
      atTop (𝓝 (-2*t^2)) := by
  have hv : Tendsto jumpVariance atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_div_const (r := (8:ℝ)) (by norm_num))
    rw [jumpVariance, le_div_iff₀ (by positivity)]
    nlinarith
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/jumpVariance n) atTop (𝓝 8) := by
    apply (div_one (8:ℝ) ▸ tendsto_add_mul_div_add_mul_atTop_nhds (4:ℝ) 2 8 one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold jumpVariance
    field_simp
    ring
  let a := fun n : ℕ => t / Real.sqrt (jumpVariance n) / 4
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp hv).const_div_atTop t).div_const 4
  have hp := (hratio.const_mul (-(t^2)/4)).mul
    (((Real.continuous_sinc.tendsto' 0 1 Real.sinc_zero).comp ha).pow 2)
  rw [show -(t^2)/4*8*1^2 = -2*t^2 by ring] at hp
  apply hp.congr'
  filter_upwards [hv.eventually_gt_atTop 0] with n hpos
  have hsin : Real.sin (a n) = a n * Real.sinc (a n) := by
    by_cases h : a n = 0 <;> simp [h, Real.sinc_of_ne_zero, mul_div_cancel₀]
  rw [show t/Real.sqrt (jumpVariance n)/2 = 2*a n by dsimp [a]; ring, Real.cos_two_mul, Real.cos_sq', hsin]
  dsimp [a]
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hpos.le]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_12218.main := by
  intro t
  let d := fun n : ℕ => 2*Real.cos (t/Real.sqrt (jumpVariance n)/2)-2
  let f := fun n k : ℕ => (n.choose k:ℝ) * catalan (n-k+1) / catalan (n+1) * (d n)^k
  have hlim (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 ((-(t^2)/2)^k/k.factorial)) := by
    convert (ProbabilityTheory.tendsto_choose_mul_pow_atTop k (deltaLimit t)).mul (catLimit k) using 2
    · dsimp [f, d]; ring
    · rw [div_mul_eq_mul_div, ← mul_pow]; ring_nf
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ (|-2*t^2|+1)^k/k.factorial := by
    filter_upwards [(deltaLimit t).abs.eventually_le_const (lt_add_one _)] with n hn k
    have hc : (catalan (n-k+1):ℝ)/catalan (n+1) ≤ 1 :=
      (div_le_one (catPos _)).mpr (mod_cast catMono (by omega))
    calc
      _ = n.choose k * ((catalan (n-k+1):ℝ)/catalan (n+1)) * |d n|^k := by
        simp [f, mul_div_assoc]
      _ ≤ (n:ℝ)^k/k.factorial*1*|d n|^k := by gcongr; apply Nat.choose_le_pow_div
      _ = |(n:ℝ)*d n|^k/k.factorial := by rw [abs_mul, Nat.abs_cast, mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (tendsto_tsum_of_dominated_convergence (NormedSpace.expSeries_div_summable _) hlim hbound).congr fun n => tsum_eq_sum fun k hk => ?_
  simp at hk
  simp [Nat.choose_eq_zero_of_lt hk]

end
