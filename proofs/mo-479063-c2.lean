import OMAStatements.S_mo_479063_c2

open Filter Real FormalMultilinearSeries OMA.S_mo_479063_c2
open scoped ContDiff Topology
noncomputable section

private def zetaEven (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) *
    bernoulli (2 * k) / (2 * k).factorial

private def term (j : ℕ) := zetaEven (j + 1) / ((2 * (j + 1)).factorial : ℝ)

private lemma convergence : Summable term := by
  have hs := (Real.summable_pow_div_factorial 1).comp_injective
    (i := fun j : ℕ => 2 * (j + 1)) (by intro a b h; dsimp at h; omega)
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left (zetaEven 1))
  · intro j
    exact div_nonneg ((hasSum_zeta_nat (Nat.succ_ne_zero j)).nonneg
      (fun n => by positivity)) (by positivity)
  · intro j
    have h : zetaEven (j+1) ≤ zetaEven 1 := by
      have a := hasSum_zeta_nat (Nat.succ_ne_zero j)
      have b := hasSum_zeta_nat (by decide : 1 ≠ 0)
      unfold zetaEven
      rw [← a.tsum_eq, ← b.tsum_eq]
      apply a.summable.tsum_le_tsum _ b.summable
      intro n
      cases n with
      | zero => simp
      | succ n =>
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_cast; omega) (by omega)
    simp only [Function.comp_apply, one_pow, ← mul_div_assoc, mul_one, term]
    exact div_le_div_of_nonneg_right h (by positivity)

private def jet (j : ℕ) : ℝ :=
  (2 * π) ^ (2 * (j + 1)) / (2 * ((2 * (j + 1)).factorial : ℝ)) * (-1) ^ (j + 2)

private lemma correction (j : ℕ) :
    (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * jet j = term j := by
  unfold jet term zetaEven
  rw [mul_pow, show (2 : ℝ) ^ (2 * (j+1)) = 2 ^ (2 * (j+1) - 1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

-- EM13 的原函数系数，常数项可调。
private def coeffP (z : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then -z else if n % 2 = 0 then
    (2 * π) ^ n / (2 * (n.factorial : ℝ)) * (-1) ^ (n / 2 + 1) / n.factorial else 0

private lemma entire (z : ℝ) : (ofScalars ℝ (coeffP z)).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le (fun i => by positivity) _
    ((Real.summable_pow_div_factorial (2 * π * (r : ℝ))).mul_left (|z| + 1))
  intro n
  rw [ofScalars_norm, Real.norm_eq_abs]
  by_cases hn : n = 0
  · simp [hn, coeffP]
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold coeffP
  rw [if_neg hn]
  split
  · rw [abs_div, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ n / (2 * n.factorial)),
        abs_of_pos (by positivity : (0 : ℝ) < n.factorial), mul_pow (2 * π) (r : ℝ), div_mul_eq_mul_div]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_self (by positivity) (by linarith)
  · rw [abs_zero, zero_mul]
    positivity

private lemma primitive (z : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ AnalyticAt ℝ F 1 ∧
      (∀ n, iteratedDeriv n F 1 = (n.factorial : ℝ) * coeffP z n) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ n, iteratedDeriv n F x = 0) := by
  let P := ofScalars ℝ (coeffP z)
  have hr : P.radius = ⊤ := entire z
  have hp := P.hasFPowerSeriesOnBall (by rw [hr]; simp)
  let G := fun x : ℝ => P.sum (x - 1)
  have hg (x : ℝ) : AnalyticAt ℝ G x := by
    have ha : AnalyticAt ℝ P.sum (x - 1) := hp.analyticAt_of_mem (by rw [hr]; simp)
    exact ha.comp (f := fun y : ℝ => y - 1) (by fun_prop)
  let b : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let F := fun x => b x * G x
  have he : F =ᶠ[𝓝 1] G := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [F, hx]
  have hc : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x => (hg x).contDiffAt
  refine ⟨F, b.contDiff.mul hc, (hg 1).congr he.symm, ?_, ?_⟩
  · intro n
    rw [he.iteratedDeriv_eq n]
    unfold G
    simp only [iteratedDeriv_comp_sub_const, sub_self]
    rw [iteratedDeriv_eq_iteratedFDeriv,
      ← hp.factorial_smul]
    simp [P, nsmul_eq_mul]
  · intro x hx n
    have hz : F =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [lt_mem_nhds (show (3:ℝ)/2 < x by linarith)] with y hy
      have hb : b y = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (1:ℝ)/2 ≤ |y - 1|
        exact le_trans (by linarith) (le_abs_self _))
      simp [F, hb]
    rw [hz.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero]

theorem OMA.solution : type_of% @OMA.S_mo_479063_c2.main := by
  let z := ∑' j, term j
  have hs : HasSum term z := convergence.hasSum
  obtain ⟨F, hc, ha, hd, hz⟩ := primitive z
  let f := deriv F
  have hf : ContDiff ℝ ∞ f := (contDiff_infty_iff_deriv.mp hc).2
  have h0 (x : ℝ) (hx : 2 ≤ x) (n : ℕ) : iteratedDeriv n f x = 0 := by
    rw [show f = deriv F from rfl, ← iteratedDeriv_succ']
    exact hz x hx _
  have he (j : ℕ) : iteratedDeriv (2*j) f 1 = 0 := by
    unfold f
    rw [← iteratedDeriv_succ', hd]
    simp [coeffP]
  have ho (j : ℕ) : iteratedDeriv (2*j+1) f 1 = jet j := by
    unfold f
    rw [← iteratedDeriv_succ', hd, show 2*j+1+1 = 2*(j+1) by omega]
    simp only [coeffP, jet, if_neg (show 2*(j+1) ≠ 0 by omega),
      if_pos (show 2*(j+1)%2 = 0 by omega), show 2*(j+1)/2 = j+1 by omega]
    field_simp
  have h1 : f 1 = 0 := by simpa using he 0
  have h2 (x : ℝ) (hx : 2 ≤ x) : f x = 0 := by simpa using h0 x hx 0
  refine ⟨z, f, ?_, hf, ha.deriv, ?_, h2, ?_⟩
  · convert Complex.hasSum_ofReal.mpr hs using 1
    funext j
    rw [Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat (Nat.succ_ne_zero j)]
    simp [term, zetaEven]
  · intro j
    refine ⟨he j, ho j, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact (h0 x hx _).symm
  · intro N hN
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hi : (∫ x in (1:ℝ)..(N:ℝ), f x) = z := by
      have hF : F 1 = -z := by simpa [coeffP] using hd 0
      have hN' : F N = 0 := by simpa using hz N hn 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := F) (fun x _ => ((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt)
        (hf.continuous.intervalIntegrable _ _), hF, hN']
      ring
    refine ⟨hi, ?_⟩
    have hsum : (∑ i ∈ Finset.Icc 1 N, f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi'
      have := (Finset.mem_Icc.mp hi').1
      by_cases h : i = 1
      · simpa [h] using h1
      exact h2 i (by exact_mod_cast (show 2 ≤ i by omega))
    have ht := hs.tendsto_sum_nat.sub_const z
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards with p
    unfold remainder
    rw [hsum, hi, h2 N hn, h1]
    simp only [h0 N hn, ho, zero_sub, mul_neg, correction, Finset.sum_neg_distrib]
    ring
