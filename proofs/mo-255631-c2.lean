import OMAStatements.S_mo_255631_c2

theorem OMA.lim0 (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s)) (nhds (k : ℝ)) (nhds 0) := by
  have h := (Complex.continuous_re.comp (Complex.differentiable_one_div_Gamma.continuous.comp
    (by fun_prop : Continuous fun s : ℝ => ((1 - s : ℝ) : ℂ)))).tendsto k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Function.comp_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv, -Complex.ofReal_sub,
    Real.Gamma_neg_nat_eq_zero] using h

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.F13 (f : ℝ[X]) (N : ℕ) (hf : f.natDegree < N) : -ramanujanF1 f N = ramanujanF3 f N := by
  set F : ℝ[X] := ∑ m ∈ Finset.range N, C (f.coeff m / (m + 1)) *
    (Polynomial.bernoulli (m+1)).map (algebraMap ℚ ℝ) with hFd
  have hF : F.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_))
    rw [coeff_bernoulli, if_neg (by simp at hi; omega)]
  have hd : fwdDiff 1 F.eval = f.eval := by
    funext x
    rw [f.eval_eq_sum_range' hf, fwdDiff, hFd, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x)
      (Polynomial.bernoulli_comp_one_add_X (m+1))
    simp [Polynomial.map_comp, eval_comp] at h
    simp [eval_map_algebraMap, add_comm x 1, h]
    field_simp
    ring
  have hI : (∫ x in (0 : ℝ)..1, F.eval x) = 0 := by
    simp_rw [hFd, eval_finsetSum, eval_mul, eval_C]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [intervalIntegral.integral_const_mul]
    erw [integral_bernoulliFun_eq_zero m.succ_ne_zero, mul_zero]
  have h0 : -F.eval 0 = ramanujanF3 f N := by
    rw [hFd, ramanujanF3, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [← coeff_zero_eq_aeval_zero', coeff_bernoulli, ← coeff_zero_eq_eval_zero (derivative^[m] f),
      coeff_iterate_derivative, Nat.descFactorial_self, Nat.factorial_succ]
    field_simp
    simp
  have hN : F = ∑ k ∈ Finset.range (N + 1),
      descPochhammer ℝ k * C ((fwdDiff 1)^[k] F.eval 0 / k.factorial) := by
    refine eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_)
    rintro _ ⟨n, rfl⟩
    have h1 := shift_eq_sum_fwdDiff_iter (1 : ℝ) F.eval n 0
    simp only [zero_add, nsmul_eq_mul, mul_one] at h1
    have h2 : ∀ k : ℕ, ((k.factorial : ℝ) * n.choose k) * ((fwdDiff 1)^[k] F.eval 0 / k.factorial)
        = n.choose k * (fwdDiff 1)^[k] F.eval 0 := fun k => by field_simp
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, h2, h1]
    refine (Finset.eventually_constant_sum (N := n+1) (n := n+N+1) (fun k hk => ?_) (by omega)).symm.trans
      (Finset.eventually_constant_sum (N := N+1) (fun k hk => ?_) (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [fwdDiff_iter_eq_zero_of_degree_lt (by omega : F.natDegree < k)]; simp
  have key : ∫ x in (0:ℝ)..1, F.eval x =
      ∑ k ∈ Finset.range (N + 1), cauchy1 k * ((fwdDiff 1)^[k] F.eval 0 / k.factorial) := by
    conv_lhs => rw [hN]
    simp only [eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_prod_range]
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_mul_const]
    rfl
  have e : ∀ k, (fwdDiff 1)^[k+1] F.eval 0 = (deltaOp^[k] f.eval) 0 := fun k => by
    rw [Function.iterate_succ_apply, hd]; rfl
  have c0 : cauchy1 0 = 1 := by simp [cauchy1, descFactR]
  rw [hI, Finset.sum_range_succ'] at key
  simp only [e, c0, Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    ← mul_div_assoc] at key
  rw [← h0, ramanujanF1, neg_neg, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1, Nat.add_sub_cancel]
  linarith

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.F34 (f : ℝ[X]) (N : ℕ) (hf : f.natDegree < N) : ramanujanF3 f N = ramanujanF4 f N := by
  set g : ℕ → ℝ := fun m => (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
      (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ)) with hg
  have h1 : ∑ m ∈ Finset.range (2 * N + 1), g m = ∑ m ∈ Finset.range N, g m :=
    Finset.eventually_constant_sum
      (fun k hk => by simp [g, iterate_derivative_eq_zero (hf.trans_le hk)]) (by omega)
  rw [ramanujanF3, ← h1, ramanujanF4]
  clear h1 hf
  induction N with
  | zero => simp [g, Polynomial.bernoulli_eval_zero]; ring
  | succ M ih =>
    have : g (2 * M + 2) = 0 := by
      simp [g, Polynomial.bernoulli_eval_zero,
        bernoulli_eq_zero_of_odd (⟨M+1, by ring⟩ : Odd (2*M+2+1)) (by omega)]
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := M), this]
    simp only [g, Polynomial.bernoulli_eval_zero] at ih ⊢
    linear_combination ih

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_255631_c2.main := by
  have hF2 : ∀ (f : ℝ[X]) (N : ℕ), ramanujanF2 f N = 0 := fun f N =>
    Finset.sum_eq_zero fun k hk => by
      rw [pochZero, (OMA.lim0 k (Finset.mem_Icc.1 hk).1).limUnder_eq, mul_zero]
  have h11 : ramanujanF3 1 1 = 1 / 2 := by
    norm_num [ramanujanF3, _root_.bernoulli_one]
  have hd : (1 : ℝ[X]).natDegree < 1 := by simp
  refine ⟨OMA.lim0, fun f N hf => ⟨hF2 f N, OMA.F13 f N hf, OMA.F34 f N hf⟩,
    fun f N hf => ⟨?_, by rw [hF2, eq_comm]⟩, by linarith [OMA.F13 1 1 hd], hF2 1 1, h11,
    by rw [← OMA.F34 1 1 hd, h11]⟩
  have := OMA.F13 f N hf
  constructor <;> intro <;> linarith
