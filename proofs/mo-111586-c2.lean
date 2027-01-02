import OMAStatements.S_mo_111586_c2

/- 高斯积分、尾积估计及 Taylor 余项的基础代码改编自 @sambabob 的
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-111586.lean
此处推广到任意截断位置和多项式次数。 -/
open Set Real Filter MeasureTheory
open scoped Nat Topology
open OMA.S_mo_111586_c2

private theorem exp_taylor_remainder (s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    ∃ y ∈ uIoo 0 s, exp s - (∑ j ∈ Finset.range (n + 1), s ^ j / (j ! : ℝ)) =
      exp y * s ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hne : (0 : ℝ) ≠ s := Ne.symm hs
  have hdiff : ContDiff ℝ (n + 1) exp := Real.contDiff_exp
  obtain ⟨y, hy₀, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hdiff.contDiffOn
  refine ⟨y, hy₀, ?_⟩
  have hd (j : ℕ) : iteratedDeriv j exp = exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul j (1 : ℝ)
  have hdWithin (j : ℕ) : iteratedDerivWithin j exp (uIcc 0 s) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (Real.contDiff_exp.contDiffAt) left_mem_uIcc, hd, exp_zero]
  rw [hd, taylor_within_apply] at hy
  simpa [hdWithin, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy

private theorem sqrt_pi_bounds : (177 / 100 : ℝ) < √π ∧ √π < 178 / 100 := by
  have h := Real.sq_sqrt Real.pi_pos.le
  have hn := Real.sqrt_nonneg π
  constructor
  · nlinarith [Real.pi_gt_d2, sq_nonneg (√π - 177 / 100)]
  · nlinarith [Real.pi_lt_d2, sq_nonneg (√π - 178 / 100)]

private theorem gaussian_integrable : Integrable (fun t : ℝ => exp (-t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)

private theorem erf_complement (x : ℝ) (hx : 0 ≤ x) :
    1 - erf x = (2 / √π) * ∫ t in Ioi x, exp (-t ^ 2) := by
  have hg : (∫ t in Ioi (0 : ℝ), exp (-t ^ 2)) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hi := intervalIntegral.integral_Ioi_sub_Ioi gaussian_integrable.integrableOn hx
  rw [hg] at hi
  rw [erf, ← hi]
  field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos]
  ring

private theorem erf_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ erf x := by
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hx (fun t _ => (exp_pos _).le))

private theorem erf_le_one (x : ℝ) (hx : 0 ≤ x) : erf x ≤ 1 := by
  apply sub_nonneg.mp
  rw [erf_complement x hx]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi (fun t _ => (exp_pos _).le))

private theorem gaussian_first_moment_integrable :
    Integrable (fun t : ℝ => t * exp (-t ^ 2)) := by
  simpa using integrable_mul_exp_neg_mul_sq (b := 1) (by norm_num)

private theorem gaussian_first_moment (x : ℝ) :
    ∫ t in Ioi x, t * exp (-t ^ 2) = exp (-x ^ 2) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => -(1 / 2) * exp (-s ^ 2))
      (t * exp (-t ^ 2)) t := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hh : HasDerivAt (fun s : ℝ => -(1 / 2) * exp (-s ^ 2))
        (-(1 / 2) * (exp (-t ^ 2) * -(2 * t))) t :=
      hsq.neg.exp.const_mul _
    rwa [show -(1 / 2) * (exp (-t ^ 2) * -(2 * t)) = t * exp (-t ^ 2) by ring] at hh
  have ht : Tendsto (fun t : ℝ => -(1 / 2) * exp (-t ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))).const_mul (-(1 / 2) : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    gaussian_first_moment_integrable.integrableOn ht]
  ring

-- On the tail from x ≥ 2, the first moment divided by two bounds the Gaussian mass.
private theorem erf_defect_bound (x : ℝ) (hx : 2 ≤ x) :
    1 - erf x ≤ (3 / 10) * exp (-x ^ 2) := by
  have hcompare := setIntegral_mono_on gaussian_integrable.integrableOn
      ((gaussian_first_moment_integrable.const_mul (1 / 2 : ℝ)).integrableOn (s := Ioi x))
      measurableSet_Ioi (fun t ht => ?_)
  · rw [integral_const_mul, gaussian_first_moment] at hcompare
    rw [erf_complement x (by linarith)]
    have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have hs' := sqrt_pi_bounds.1
    calc
      _ ≤ (2 / √π) * ((1 / 2) * (exp (-x ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hcompare (by positivity)
      _ = (1 / (2 * √π)) * exp (-x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by linarith)) (by positivity)
  · change exp (-t ^ 2) ≤ (1 / 2) * (t * exp (-t ^ 2))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by have := mem_Ioi.mp ht; linarith)


private theorem tail (N : ℕ) :
    ∃ p : ℝ, HasProd (fun n : ℕ => erf (↑(n + (N + 1)) + 1)) p ∧
      1 - (3 / 8 : ℝ) ^ ((N + 2) ^ 2) ≤ p ∧ p ≤ 1 := by
  classical
  let f := fun n : ℕ => erf (↑(n + (N + 1)) + 1)
  let B := (3 / 8 : ℝ) ^ ((N + 2) ^ 2)
  let bound := fun n : ℕ => (3 / 10 : ℝ) * B * (1 / 2) ^ n
  have hq : exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [exp_neg]
    calc
      _ ≤ (8 / 3 : ℝ)⁻¹ := (inv_le_inv₀ (exp_pos _) (by norm_num)).2
        (by linarith [exp_one_gt_d9])
      _ = _ := by norm_num

  have defect (n : ℕ) : 1 - f n ≤ bound n := by
    let x : ℝ := ↑(n + (N + 1)) + 1
    have hx : 2 ≤ x := by dsimp [x]; push_cast; linarith
    have he : exp (-x ^ 2) ≤ exp (↑((N + 2)^2 + n : ℕ) * (-1)) := by
      apply exp_le_exp.mpr
      dsimp [x]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ (n : ℝ) * N by positivity]
    rw [exp_nat_mul, pow_add] at he
    refine (erf_defect_bound x hx).trans ?_
    unfold bound
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul
      (pow_le_pow_left₀ (exp_pos _).le hq _)
      (pow_le_pow_left₀ (exp_pos _).le (hq.trans (by norm_num)) _) (by positivity)
      (by positivity))) (by norm_num)
  have h0 (n : ℕ) : 0 ≤ f n := erf_nonneg _ (by positivity)
  have h1 (n : ℕ) : f n ≤ 1 := erf_le_one _ (by positivity)
  have anti : Antitone (fun s : Finset ℕ => ∏ n ∈ s, f n) := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_le_one hst (fun n _ => h0 n) (fun n _ _ => h1 n)
  have bdd : BddBelow (Set.range fun s : Finset ℕ => ∏ n ∈ s, f n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg (fun n _ => h0 n)
  -- Since each partial product is at most one, adjoining a factor adds at most its defect.
  have hdef (s : Finset ℕ) : 1 - ∏ n ∈ s, f n ≤ ∑ n ∈ s, bound n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hns ih =>
      rw [Finset.prod_insert hns, Finset.sum_insert hns]
      have hp : (∏ k ∈ s, f k) ≤ 1 :=
        Finset.prod_le_one (fun k _ => h0 k) (fun k _ => h1 k)
      have hm := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (h1 n))
      have hn : 1 - f n ≤ bound n := defect n
      calc
        _ = (∏ k ∈ s, f k) * (1 - f n) + (1 - ∏ k ∈ s, f k) := by ring
        _ ≤ bound n + ∑ k ∈ s, bound k := add_le_add
          (hm.trans (by simpa only [one_mul] using hn)) ih
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∑' n : ℕ, bound n) = 3 / 5 * B := by
    dsimp only [bound]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  refine ⟨⨅ s : Finset ℕ, ∏ n ∈ s, f n, tendsto_atTop_ciInf anti bdd, ?_, ?_⟩
  · apply le_ciInf
    intro s
    have hs := (hgeom.mul_left (3 / 10 * B : ℝ)).sum_le_tsum s (fun n _ => show 0 ≤ bound n by positivity)
    change (∑ n ∈ s, bound n) ≤ ∑' n : ℕ, bound n at hs
    rw [hsum] at hs
    change 1 - B ≤ _
    linarith [hdef s, show 0 ≤ B by positivity]
  · simpa only [Finset.prod_empty] using ciInf_le bdd (∅ : Finset ℕ)

private noncomputable def term (j : ℕ) (t : ℝ) : ℝ := (-t ^ 2) ^ j / (j ! : ℝ)

private theorem pointwise (m : ℕ) (t R : ℝ) (ht : 0 ≤ t) (h : t ≤ R) :
    ‖exp (-t ^ 2) - ∑ j ∈ Finset.range (m+1), term j t‖ ≤
      (R ^ 2) ^ (m+1) / ((m+1)! : ℝ) := by
  by_cases hz : t = 0
  · subst t
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [term]
      positivity
    · intro j _ hj
      simp [term, zero_pow hj]
  obtain ⟨y, hy, he⟩ := exp_taylor_remainder (-t ^ 2) (by exact neg_ne_zero.mpr (pow_ne_zero 2 hz)) m
  have hy0 : y ≤ 0 := by
    rw [Set.uIoo_of_ge (by nlinarith : -t ^ 2 ≤ 0)] at hy
    exact hy.2.le
  unfold term
  rw [he, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos y), abs_pow,
    abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑((m+1)!))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr hy0)).trans
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ht h 2) _)

private theorem factor_error (m : ℕ) (x R : ℝ) (hx : 0 ≤ x) (h : x ≤ R) :
    |erf x - max 0 (min 1 (poly m x))| ≤
      2 / √π * ((R ^ 2) ^ (m+1) / ((m+1)! : ℝ) * R) := by
  have hint (j : ℕ) : IntervalIntegrable (term j) volume 0 x :=
    Continuous.intervalIntegrable (by unfold term; fun_prop) _ _
  have hp : poly m x = 2 / √π * ∫ t in (0 : ℝ)..x,
      ∑ j ∈ Finset.range (m+1), term j t := by
    rw [intervalIntegral.integral_finsetSum (f := term) (fun j _ => hint j)]
    unfold poly
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    have hid (t : ℝ) : (-t ^ 2) ^ j = (-1 : ℝ) ^ j * t ^ (2*j) := by
      rw [show -t ^ 2 = (-1 : ℝ) * t ^ 2 by ring, mul_pow, pow_mul]
    simp_rw [hid]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    simp
  have hc : Continuous (fun t => ∑ j ∈ Finset.range (m+1), term j t) := by
    unfold term
    fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (f := fun t => exp (-t ^ 2) - ∑ j ∈ Finset.range (m+1), term j t)
    (fun t ht => by
      rw [Set.uIoc_of_le hx] at ht
      exact pointwise m t R ht.1.le (ht.2.trans h))
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable _ _), Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at hi
  have ha : |erf x - poly m x| ≤ 2 / √π * ((R ^ 2) ^ (m+1) / ((m+1)! : ℝ) * R) := by
    rw [hp, erf, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √π)]
    exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left h (by positivity)))
      (by positivity)
  refine le_trans ?_ ha
  have h0 := erf_nonneg x hx
  have h1 := erf_le_one x hx
  rw [abs_le]
  constructor <;> cases le_total (poly m x) 1 with
  | inl hl =>
    rw [min_eq_right hl]
    rcases le_total 0 (poly m x) with h' | h'
    · rw [max_eq_right h']
      linarith [le_abs_self (erf x - poly m x), neg_le_abs (erf x - poly m x)]
    · rw [max_eq_left h']
      linarith [le_abs_self (erf x - poly m x), abs_nonneg (erf x - poly m x)]
  | inr hl =>
    rw [min_eq_left hl, max_eq_right zero_le_one]
    linarith [neg_le_abs (erf x - poly m x), abs_nonneg (erf x - poly m x)]

private theorem product_error (f g : ℕ → ℝ) (d : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (n : ℕ) (hd : ∀ i < n, |f i - g i| ≤ d) :
    |(∏ i ∈ Finset.range n, f i) - ∏ i ∈ Finset.range n, g i| ≤ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := ∏ i ∈ Finset.range n, f i
    let b := ∏ i ∈ Finset.range n, g i
    have ha : 0 ≤ a := Finset.prod_nonneg (fun i _ => (hf i).1)
    have ha' : a ≤ 1 := Finset.prod_le_one (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_succ, add_mul, one_mul, add_comm (_ * d)]
    change |a * f n - b * g n| ≤ _
    rw [show a * f n - b * g n = a * (f n - g n) + (a - b) * g n by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans (hd n (by omega))
    · rw [abs_mul, abs_of_nonneg (hg n).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg n).2).trans (ih (fun i hi => hd i (by omega)))

private theorem accuracy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, errorBound N m < ε := by
  have ht : Tendsto (fun N : ℕ => (3 / 8 : ℝ) ^ ((N + 2) ^ 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num)).comp
      ((tendsto_pow_atTop (α := ℕ) (n := 2) (by decide)).comp (tendsto_add_atTop_nat 2))
  filter_upwards [ht.eventually_lt_const hε] with N hN
  have hm := (FloorSemiring.tendsto_pow_div_factorial_atTop ((N + 1 : ℝ)^2)).comp
    (tendsto_add_atTop_nat 1)
  have he : Tendsto (errorBound N) atTop (𝓝 ((3 / 8 : ℝ) ^ ((N + 2) ^ 2))) := by
    unfold errorBound
    simpa only [mul_zero, zero_mul, add_zero, Function.comp_def] using
      (((hm.mul_const (N + 1 : ℝ)).const_mul (2 / √π)).const_mul (N + 1 : ℝ)).const_add
        ((3 / 8 : ℝ) ^ ((N + 2) ^ 2))
  exact he.eventually_lt_const hN

theorem OMA.solution : type_of% @OMA.S_mo_111586_c2.main := by
  let f := fun n : ℕ => erf (n + 1)
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 :=
    ⟨erf_nonneg _ (by positivity), erf_le_one _ (by positivity)⟩
  refine ⟨?_, ?_, accuracy⟩
  · obtain ⟨p, hp, _⟩ := tail 0
    exact (HasProd.prod_range_mul (f := f) (k := 0 + 1) hp).multipliable
  intro N m
  obtain ⟨p, hp, hl, hu⟩ := tail N
  rw [(HasProd.prod_range_mul (f := f) (k := N + 1) hp).tprod_eq]
  let a := ∏ i ∈ Finset.range (N + 1), f i
  have ha : 0 ≤ a := Finset.prod_nonneg (fun i _ => (hf i).1)
  have ha' : a ≤ 1 := Finset.prod_le_one (fun i _ => (hf i).1) (fun i _ => (hf i).2)
  unfold errorBound
  refine (abs_sub_le (a * p) a (approxProd N m)).trans (add_le_add ?_ ?_)
  · rw [← mul_sub_one, abs_mul, abs_of_nonneg ha, abs_of_nonpos (sub_nonpos.mpr hu)]
    exact (mul_le_of_le_one_left (by linarith) ha').trans (by linarith)
  · let g := fun i : ℕ => max 0 (min 1 (poly m (i + 1)))
    have hg (i : ℕ) : 0 ≤ g i ∧ g i ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have h := product_error f g _ hf hg (N+1) (fun i hi =>
      factor_error m (i+1) (N+1) (by positivity) (by
        have : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hi
        linarith))
    rw [Nat.cast_succ] at h
    exact h
