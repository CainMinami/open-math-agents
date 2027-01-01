import OMAStatements.S_mo_322235_c2

open OMA.S_mo_322235_c2 Real Filter Topology Finset
open _root_.Polynomial hiding coeff

private lemma bcont (x : ℝ) : ContinuousAt (fun t => bracket t x) 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const x).exp).tendsto_slope_zero
  simp only [zero_add, zero_mul, exp_zero, one_mul, smul_eq_mul] at h
  rw [show bracket 0 x = x by simp [bracket]]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp [bracket, hn, div_eq_mul_inv, mul_comm]

private lemma bn (t : ℝ) (k : ℕ) : bracket t (k+1 : ℝ) ≠ 0 := by
  unfold bracket
  split
  · positivity
  · rename_i ht
    exact div_ne_zero (sub_ne_zero.mpr (mt (fun h => Real.exp_injective (h.trans Real.exp_zero.symm))
      (mul_ne_zero ht (by positivity)))) ht

private lemma gcont (k : ℕ) (x : ℝ) : ContinuousAt (fun t => gaussian t x k) 0 := by
  induction k generalizing x with
  | zero => simp [gaussian, continuousAt_const]
  | succ k ih =>
    simp only [gaussian]
    exact ((bcont x).mul (ih (x-1))).div (bcont _) (bn 0 k)

private lemma gzero (k : ℕ) (x : ℝ) : gaussian 0 x k = Ring.choose x k := by
  induction k generalizing x with
  | zero => simp [gaussian]
  | succ k ih =>
    rw [gaussian, ih, Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_left]
    simp only [bracket, if_true, smeval_mul, smeval_comp, smeval_X, smeval_sub,
      smeval_one, pow_one, pow_zero, one_smul, smul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_inv_rev]
    ring

private noncomputable def prevTerm (t : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => exp (-t) * bracket t (j+1 : ℝ) * coeff t k j

private lemma stepC (t : ℝ) (k j : ℕ) :
    coeff t (k+1) j = (exp (t*j) * bracket t ↑(k-j) * coeff t k j +
      prevTerm t k j) / bracket t (k+1 : ℝ) := by
  cases j <;> simp [coeff, prevTerm]

private lemma ccont (k j : ℕ) : ContinuousAt (fun t => coeff t k j) 0 := by
  induction k generalizing j with
  | zero => simp [coeff, continuousAt_const]
  | succ k ih =>
    simp only [stepC]
    refine ContinuousAt.div (ContinuousAt.add
      (((Real.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const)).mul (bcont _)).mul (ih j)) ?_)
      (bcont _) (bn 0 k)
    cases j with
    | zero => exact continuousAt_const
    | succ r => exact (((Real.continuous_exp.continuousAt.comp continuousAt_id.neg).mul (bcont _)).mul (ih r))

private lemma czero (k j : ℕ) (hj : j < k) : coeff 0 k j = 1 / (j+1 : ℝ) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [stepC]
    cases j with
    | zero =>
      rw [prevTerm]
      cases k with
      | zero => simp [bracket]
      | succ k =>
        rw [ih 0 (by omega)]
        simp [bracket]
        positivity
    | succ j =>
      rw [prevTerm, ih j (by omega)]
      by_cases h : j+1 = k
      · subst k
        simp [bracket]
        field_simp
      · rw [ih (j+1) (by omega), Nat.cast_sub (by omega : j+1 ≤ k)]
        simp only [bracket, if_true, zero_mul, neg_zero, exp_zero, Nat.cast_succ]
        field_simp
        ring

private lemma bd (t x : ℝ) : HasDerivAt (fun y => bracket t y) (exp (t*x)) x := by
  by_cases ht : t = 0
  · subst t
    simpa [bracket] using hasDerivAt_id' x
  have h := ((((hasDerivAt_id' x).const_mul t).exp).sub_const 1).div_const t
  simpa [bracket, ht, show exp (t*x) * t / t = exp (t*x) by field_simp] using h

private lemma splitB (t x a : ℝ) :
    exp (-t) * bracket t x =
      exp (t*(a-1)) * bracket t (x-a) + exp (-t) * bracket t a := by
  by_cases ht : t = 0
  · simp [ht, bracket]
  rw [show t*(a-1) = -t+t*a by ring, exp_add]
  simp only [bracket, if_neg ht, mul_sub, exp_sub]
  field_simp
  ring

private lemma raiseG (t x : ℝ) (n : ℕ) :
    bracket t ↑(n+1) * gaussian t x (n+1) =
    bracket t x * gaussian t (x-1) n := by
  rw [gaussian, Nat.cast_succ, mul_div_cancel₀ _ (bn t n)]

private lemma expandSum (t x : ℝ) (k : ℕ) :
    (∑ j ∈ range (k+1), coeff t (k+1) j * gaussian t (x-(j+1 : ℝ)) (k-j)) =
    (gaussian t (x-1) k + exp (-t) * bracket t x *
      ∑ j ∈ range k, coeff t k j * gaussian t (x-1-(j+1 : ℝ)) (k-(j+1))) /
      bracket t (k+1 : ℝ) := by
  simp only [stepC, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, sum_add_distrib]
  congr 1
  rw [sum_range_succ, sum_range_succ' (fun j =>
    prevTerm t k j * gaussian t (x-(j+1 : ℝ)) (k-j))]
  have bz : bracket t 0 = 0 := by simp [bracket]
  simp only [Nat.sub_self, Nat.cast_zero, bz, mul_zero, zero_mul, add_zero,
    prevTerm, one_mul, zero_add, Nat.sub_zero]
  rw [← add_assoc, add_comm _ (gaussian t (x-1) k), ← sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hg : bracket t ↑(k-j) * gaussian t (x-(j+1 : ℝ)) (k-j) =
      bracket t (x-(j+1 : ℝ)) * gaussian t (x-1-(j+1 : ℝ)) (k-(j+1)) := by
    rw [show k-j = k-(j+1)+1 by omega, raiseG, show x-(j+1 : ℝ)-1 = x-1-(j+1 : ℝ) by ring]
  rw [splitB t x (j+1), add_sub_cancel_right, Nat.cast_succ,
    show x-((j : ℝ)+1+1) = x-1-(j+1 : ℝ) by ring]
  linear_combination exp (t*j) * coeff t k j * hg

private lemma gd (k : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => gaussian t y k)
      (exp (t*x) * ∑ j ∈ range k,
        coeff t k j * gaussian t (x - (j+1 : ℝ)) (k-(j+1))) x := by
  induction k generalizing x with
  | zero => simpa [gaussian] using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have h := (ih (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
    have d := ((bd t x).mul h).div_const (bracket t (k+1 : ℝ))
    simp only [Nat.succ_sub_succ_eq_sub, expandSum]
    simp only [Function.comp_def, mul_one] at d
    simp only [gaussian]
    convert d using 1 <;> try rfl
    rw [show t*(x-1) = t*x + -t by ring, exp_add]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322235_c2.main := by
  intro k x
  refine ⟨gd k x, ?_, ?_⟩
  · intro j hj
    have h : ContinuousAt (fun t => exp (t*x) * coeff t k j) 0 :=
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const)).mul (ccont k j)
    simpa only [zero_mul, exp_zero, one_mul, czero k j hj] using h.tendsto
  · simpa only [gzero] using (gcont k x).tendsto
