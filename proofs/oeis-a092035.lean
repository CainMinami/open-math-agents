import OMAStatements.S_oeis_a092035

section

open Real Finset

noncomputable def w (n : ℕ) : ℝ := 1 / (((n+1).factorial : ℝ) * (n.factorial : ℝ))

noncomputable def Bj (j n : ℕ) : ℝ :=
  2 * 4 ^ n * ((2*j).factorial : ℝ) * (n.factorial : ℝ) * ((n+j).factorial : ℝ) /
    ((j.factorial : ℝ) * ((2*n+2*j+1).factorial : ℝ))

lemma beta (n : ℕ) : ∀ j : ℕ, ∫ t in (-1:ℝ)..1, t^(2*j) * (1 - t^2)^n = Bj j n := by
  induction n with
  | zero =>
    intro j
    simp [Bj, (odd_two_mul_add_one j).neg_one_pow, Nat.factorial_succ]
    field_simp
    ring
  | succ n ih =>
    intro j
    have e : ∀ t:ℝ, t^(2*j) * (1 - t^2)^(n+1)
        = t^(2*j) * (1-t^2)^n - t^(2*(j+1)) * (1-t^2)^n := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih, ih]
    unfold Bj
    rw [show 2*(n+1)+2*j+1 = 2*n+2*(j+1)+1 by ring, show n+1+j = n+(j+1) by ring]
    simp only [mul_add, mul_one, ← add_assoc, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma hasSum_int {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (c : ℕ → ℝ)
    (hF : ∀ n, ContinuousOn (F n) (Set.Icc (-1) 1))
    (hb : ∀ n, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖F n t‖ ≤ c n) (hc : Summable c)
    (hl : ∀ t ∈ Set.Icc (-1:ℝ) 1, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t in (-1:ℝ)..1, F n t) (∫ t in (-1:ℝ)..1, f t) := by
  have hsub : Set.uIoc (-1:ℝ) 1 ⊆ Set.Icc (-1) 1 :=
    Set.uIoc_subset_uIcc.trans_eq (Set.uIcc_of_le (by norm_num))
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => c n)
    (fun n => ((hF n).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (fun n => .of_forall fun t ht => hb n t (hsub ht)) (.of_forall fun _ _ => hc)
    intervalIntegrable_const (.of_forall fun t ht => hl t (hsub ht))

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma w_summable : Summable w := by
  refine Summable.of_nonneg_of_le w_nonneg (fun n => ?_) (Real.summable_pow_div_factorial 1)
  rw [one_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _)))

lemma u_le {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) : ‖(1 - t^2)^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (abs_le.2 (by constructor <;> nlinarith [ht.1, ht.2]))

noncomputable def W (t : ℝ) : ℝ := ∑' n, w n * (1 - t^2)^n

lemma term_le {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) : ‖w n * (1 - t^2)^n‖ ≤ w n :=
  (norm_mul_le_of_le (Real.norm_of_nonneg (w_nonneg n)).le (u_le ht n)).trans_eq (mul_one _)

lemma W_cont : ContinuousOn W (Set.Icc (-1) 1) :=
  continuousOn_tsum (fun n => by fun_prop) w_summable (fun n _ ht => term_le ht n)

lemma intW (p : ℝ → ℝ) (hp : Continuous p) :
    HasSum (fun n => w n * ∫ t in (-1:ℝ)..1, p t * (1 - t^2)^n)
      (∫ t in (-1:ℝ)..1, p t * W t) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn (s := Set.Icc (-1:ℝ) 1))
  have := hasSum_int (F := fun n t => p t * (w n * (1 - t^2)^n)) (f := fun t => p t * W t)
    (fun n => P * w n) (fun n => by fun_prop)
    (fun n t ht => norm_mul_le_of_le (hP t ht) (term_le ht n))
    (w_summable.mul_left P)
    (fun t ht => (Summable.of_norm_bounded w_summable (term_le ht)).hasSum.mul_left (p t))
  simpa only [mul_left_comm (p _), intervalIntegral.integral_const_mul] using this

lemma core (z : ℝ) (hz : 4 ≤ z^2) :
    Real.cos (Real.sqrt (z^2 - 4)) = Real.cos z + ∫ t in (-1:ℝ)..1, Real.cos (z * t) * W t := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ × ℕ → ℝ, L = fun p => (-z^2)^p.2 * 4^p.1 * ((p.2+p.1).factorial : ℝ) /
    ((p.2.factorial : ℝ) * (p.1.factorial : ℝ) * ((2*p.2+2*p.1).factorial : ℝ)) := ⟨_, rfl⟩
  have hLs : Summable L := by
    refine Summable.of_norm_bounded (summable_mul_of_summable_norm
      (Real.summable_pow_div_factorial 4).norm (Real.summable_pow_div_factorial (z^2)).norm)
      (fun ⟨n, j⟩ => ?_)
    have h : ((j+n).factorial : ℝ) / (2*j+2*n).factorial ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le (by omega)) (by positivity)
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) h)
    simp [hL]
    ring
  have hanti : ∀ N, ∑ p ∈ antidiagonal N, L p = (4 - z^2)^N / ((2*N).factorial : ℝ) := by
    intro N
    rw [sub_eq_add_neg, (Commute.all (4:ℝ) (-z^2)).add_pow', Finset.sum_div]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hab
    simp only [hL, nsmul_eq_mul, Nat.cast_add_choose, add_comm b, ← mul_add]
    field_simp
  have h2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hLs.hasSum).sigma
    fun N => (antidiagonal N).hasSum L
  have h3 := Real.hasSum_cos (Real.sqrt (z^2 - 4))
  simp only [pow_mul, Real.sq_sqrt (sub_nonneg.2 hz), ← mul_pow, neg_one_mul, neg_sub, ← hanti] at h3
  have hg := hLs.hasSum.prod_fiberwise (fun n => (hLs.prod_factor n).hasSum)
  rw [h2.unique h3, ← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hg
  have hg0 : ∑' j, L (0, j) = Real.cos z := by
    rw [Real.cos_eq_tsum]
    exact tsum_congr fun j => by
      simp [hL, neg_pow (z^2), ← pow_mul]
      field_simp
  have hgs : ∀ n, ∑' j, L (n+1, j) = w n * ∫ t in (-1:ℝ)..1, Real.cos (z * t) * (1 - t^2)^n := by
    intro n
    have := hasSum_int (F := fun j t => (-z^2 * t^2)^j / ((2*j).factorial : ℝ) * (1 - t^2)^n)
      (f := fun t => Real.cos (z * t) * (1 - t^2)^n)
      (fun j => (z^2)^j / ((2*j).factorial : ℝ)) (fun j => by fun_prop)
      (fun j t ht => by
        have : ‖-z^2 * t^2‖ ≤ z^2 := by
          rw [neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (sq_nonneg z) (by nlinarith [ht.1, ht.2])
        refine (norm_mul_le_of_le ?_ (u_le ht n)).trans_eq (mul_one _)
        rw [norm_div, norm_pow, Real.norm_natCast]
        gcongr)
      (by simpa only [pow_mul] using (Real.hasSum_cosh z).summable)
      (fun t _ => by
        simpa only [neg_mul, ← mul_pow, neg_pow ((z*t)^2), ← pow_mul] using
          (Real.hasSum_cos (z*t)).mul_right _)
    refine (tsum_congr fun j => ?_).trans (this.mul_left (w n)).tsum_eq
    simp only [mul_pow, ← pow_mul, mul_div_right_comm, mul_assoc,
      intervalIntegral.integral_const_mul, beta]
    simp only [hL, w, Bj]
    rw [show 2*j+2*(n+1) = (2*n+2*j+1)+1 by ring, show j+(n+1) = (n+j)+1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp only [hgs, hg0] at hg
  have := hg.unique (intW (fun t => Real.cos (z * t)) (by fun_prop))
  linarith

lemma fourier_alt {θ : ℝ} (h1 : -π ≤ θ) (h2 : θ ≤ π) :
    HasSum (fun k : ℕ => (-1:ℝ)^k / (((k+1 : ℕ) : ℝ))^2 * Real.cos (((k+1 : ℕ) : ℝ) * θ))
      (π^2/12 - θ^2/4) := by
  have hpi := Real.pi_pos
  have hx : (θ + π) / (2*π) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  convert ((hasSum_nat_add_iff' 1).2 (hasSum_one_div_nat_pow_mul_cos one_ne_zero hx)).neg using 1
  · rfl
  · funext k
    rw [show 2 * π * ((k + 1 : ℕ) : ℝ) * ((θ + π) / (2 * π))
        = ((k+1 : ℕ) : ℝ) * θ + ((k+1 : ℕ) : ℝ) * π by field_simp,
      Real.cos_add_nat_mul_pi, pow_succ]
    ring
  · norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Nat.factorial]
    field_simp
    ring

lemma m : HasSum (fun n => w n * (Bj 0 n - 2 * Bj 1 n)) (Real.exp (-2) + 1) := by
  convert ((hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh 2)).sub
    ((hasSum_nat_add_iff' 1).2 (Real.hasSum_sinh 2)) using 1
  · rfl
  · funext n
    simp [w, Bj, mul_add, pow_add, pow_mul, Nat.factorial_succ]
    field_simp
    ring
  · simp
    linear_combination -Real.cosh_sub_sinh 2

theorem OMA.solution : type_of% @OMA.S_oeis_a092035.main := by
  have hpi3 := Real.pi_gt_three
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (2 * π^2/3) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ Real.sqrt_nonneg _
  have hσ2 : σ^2 = 2*π^2/3 := hσ ▸ Real.sq_sqrt (by positivity)
  have hσπ : σ ≤ π := by nlinarith
  have hz : ∀ k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * π ^ 2 / 3 - 4 = (((k+1:ℕ):ℝ)*σ)^2 - 4 := by
    intro k; rw [mul_pow, hσ2]; ring
  have hz4 : ∀ k : ℕ, 4 ≤ (((k+1:ℕ):ℝ)*σ)^2 := fun k => by
    rw [mul_pow, hσ2]
    have : (1:ℝ) ≤ ((k+1:ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg π)]
  have hA := fourier_alt (θ := σ) (by linarith) hσπ
  have hB := hasSum_int
    (F := fun k t => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.cos (((k+1:ℕ):ℝ) * σ * t) * W t))
    (f := fun t => (π^2/12 - (σ*t)^2/4) * W t)
    (fun k => 1 / (((k+1:ℕ):ℝ))^2 * (1 * ∑' n, w n))
    (fun k => .mul (by fun_prop) (.mul (by fun_prop) W_cont))
    (fun k t ht => norm_mul_le_of_le (by
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Real.norm_natCast])
      (norm_mul_le_of_le (Real.abs_cos_le_one _)
        (tsum_of_norm_bounded w_summable.hasSum (term_le ht))))
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_right _)
    (fun t ht => by
      simpa only [mul_assoc] using (fourier_alt (θ := σ*t) (by nlinarith [ht.1])
        (by nlinarith [ht.2])).mul_right (W t))
  have hC := intW (fun t => π^2/12 - (σ*t)^2/4) (by fun_prop)
  have hi : ∀ n, ∫ t in (-1:ℝ)..1, (π^2/12 - (σ*t)^2/4) * (1-t^2)^n
      = π^2/12 * (Bj 0 n - 2 * Bj 1 n) := by
    intro n
    rw [← beta, ← beta, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
    congr 1; funext t; rw [mul_pow, hσ2]; ring
  simp only [hi, mul_left_comm (w _)] at hC
  simp only [hz, core _ (hz4 _), mul_add, ← intervalIntegral.integral_const_mul]
  rw [(hA.add hB).tsum_eq, hC.unique (m.mul_left _), hσ2, Real.exp_neg,
    show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  ring

end
