-- Credit: @CainMinami
import OMAReductions.R_Erdos890_erdos_890_parts_b_R2

open Filter Finset Real Topology
open scoped Nat.Prime ArithmeticFunction.omega Chebyshev

private lemma omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

private lemma omega_primorial (k : ℕ) : ω (primorial k) = Nat.primeCounting k := by
  rw [omega_eq_card_primeFactors, primeFactors_primorial, Nat.primesLE_eq_filter_range,
    Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma term_eq_coe (n : ℕ) :
    (∑ i ∈ range 1, (ω (n + i) : EReal)) * (log (log n) / log n) =
      (((ω n : ℝ) * (log (log n) / log n) : ℝ) : EReal) := by
  simp only [sum_range_one, add_zero]
  rw [← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_mul]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_rpow_log (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => log (log (n : ℝ)) / (log (n : ℝ)) ^ ε) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp tendsto_log_nat_atTop

private lemma omega_mul_log_log_div_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (hn : 0 < n) (hlog : 1 < log (n : ℝ)) :
    (ω n : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)) ≤
      log (log (n : ℝ)) / (log (n : ℝ)) ^ ε + 1 / (1 - ε) := by
  have hlog_pos : 0 < log (n : ℝ) := by linarith
  have hll_pos : 0 < log (log (n : ℝ)) := Real.log_pos hlog
  have h1mε : 0 < 1 - ε := by linarith
  set T : ℝ := (log (n : ℝ)) ^ (1 - ε)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hlog_pos _
  set S_small : Finset ℕ := n.primeFactors.filter (fun p => (p : ℝ) ≤ T)
  set S_big : Finset ℕ := n.primeFactors.filter (fun p => ¬ ((p : ℝ) ≤ T))
  have hcard : n.primeFactors.card = S_small.card + S_big.card :=
    (Finset.card_filter_add_card_filter_not (s := n.primeFactors)
      (p := fun p => (p : ℝ) ≤ T)).symm
  have hsmall_sub : S_small ⊆ Finset.Icc 1 ⌊T⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hpT⟩
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, Nat.le_floor hpT⟩
  have hsmall_card : (S_small.card : ℝ) ≤ T := by
    have h1 : S_small.card ≤ ⌊T⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsmall_sub
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hT_pos.le)
  have hbig_prod_nat : ∏ p ∈ S_big, p ≤ n := by
    calc ∏ p ∈ S_big, p
        ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hbig_pow : T ^ S_big.card ≤ (n : ℝ) := by
    calc T ^ S_big.card
        = ∏ _p ∈ S_big, T := (Finset.prod_const T).symm
      _ ≤ ∏ p ∈ S_big, (p : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => hT_pos.le) (fun p hp => ?_)
          exact le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2)
      _ = ((∏ p ∈ S_big, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ (n : ℝ) := by exact_mod_cast hbig_prod_nat
  have hbig_log : (S_big.card : ℝ) * ((1 - ε) * log (log (n : ℝ))) ≤ log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hT_pos _) hbig_pow
    rw [Real.log_pow, Real.log_rpow hlog_pos] at h1
    exact h1
  have hbig_bound : (S_big.card : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)) ≤ 1 / (1 - ε) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos h1mε hlog_pos)
    have hL : (S_big.card : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)) * ((1 - ε) * log (n : ℝ)) =
        (S_big.card : ℝ) * ((1 - ε) * log (log (n : ℝ))) := by
      field_simp [hlog_pos.ne']
    have hR : (1 / (1 - ε)) * ((1 - ε) * log (n : ℝ)) = log (n : ℝ) := by
      field_simp [h1mε.ne']
    rw [hL, hR]
    exact hbig_log
  have hT_mul : T * (log (log (n : ℝ)) / log (n : ℝ)) =
      log (log (n : ℝ)) / (log (n : ℝ)) ^ ε := by
    have hTrw : T = log (n : ℝ) / (log (n : ℝ)) ^ ε := by
      rw [show T = (log (n : ℝ)) ^ (1 - ε) from rfl, Real.rpow_sub hlog_pos, Real.rpow_one]
    rw [hTrw]
    have hrpow_pos : 0 < (log (n : ℝ)) ^ ε := Real.rpow_pos_of_pos hlog_pos _
    field_simp [hlog_pos.ne', hrpow_pos.ne']
  have hfrac_nonneg : 0 ≤ log (log (n : ℝ)) / log (n : ℝ) := div_nonneg hll_pos.le hlog_pos.le
  rw [omega_eq_card_primeFactors, hcard, Nat.cast_add, add_mul]
  have hsmall_term : (S_small.card : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)) ≤
      log (log (n : ℝ)) / (log (n : ℝ)) ^ ε := by
    rw [← hT_mul]
    exact mul_le_mul_of_nonneg_right hsmall_card hfrac_nonneg
  linarith

private lemma limsup_le_one :
    limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop ≤ 1 := by
  by_contra hlt
  have hlt' : (1 : EReal) < limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop := not_le.mp hlt
  obtain ⟨r, h1r, hrL⟩ := EReal.exists_between_coe_real hlt'
  have hr : (1 : ℝ) < r := by exact_mod_cast h1r
  set ε : ℝ := (r - 1) / (2 * r)
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hinv_lt : 1 / (1 - ε) < r := by
    rw [div_lt_iff₀ h1mε_pos]
    have hmul : r * (1 - ε) = (r + 1) / 2 := by
      dsimp only [ε]
      field_simp [show (r : ℝ) ≠ 0 by linarith]
      ring
    linarith
  set η : ℝ := r - 1 / (1 - ε)
  have hη : 0 < η := by linarith
  have h_ev1 : ∀ᶠ n : ℕ in atTop, log (log (n : ℝ)) / (log (n : ℝ)) ^ ε < η :=
    (tendsto_log_log_div_rpow_log ε hε0).eventually (gt_mem_nhds hη)
  have h_ev2 : ∀ᶠ n : ℕ in atTop, 1 < log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop 1)
  have h_ev3 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range 1, (ω (n + i) : EReal)) * (log (log n) / log n) ≤ (r : EReal) := by
    filter_upwards [h_ev1, h_ev2, h_ev3] with n h1 h2 h3
    rw [term_eq_coe]
    exact_mod_cast (omega_mul_log_log_div_log_le hε0 hε1 h3 h2).trans (by linarith)
  have hle : limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop ≤ (r : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) h_ev
  exact not_lt_of_ge hle hrL

private lemma eventually_quarter_le_theta :
    ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) * (k : ℝ) ≤ θ (k : ℝ) := by
  have h_log_div : Tendsto (fun k : ℕ => log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun k : ℕ => log 2 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_sqrt : Tendsto (fun k : ℕ => 2 * (log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul 2
  have h_sum : Tendsto
      (fun k : ℕ => log 2 / (k : ℝ) + log (k : ℝ) / (k : ℝ) +
        2 * (log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (h_inv.add h_log_div).add h_sqrt
  have h_gap : (0 : ℝ) < log 2 - 1 / 4 := by
    have h2 := Real.log_two_gt_d9
    linarith
  have h_ev1 := h_sum.eventually (gt_mem_nhds h_gap)
  have h_ev2 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  filter_upwards [h_ev1, h_ev2] with k hk1 hk2
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_add : log ((k : ℝ) + 1) ≤ log 2 + log (k : ℝ) := by
    rw [← Real.log_mul (by norm_num) hk_pos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hsqrt_eq : 2 * √(k : ℝ) * log (k : ℝ) / (k : ℝ) =
      2 * (log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have hhalf_pos : 0 < (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have hsq : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    field_simp [hk_pos.ne', hhalf_pos.ne']
    rw [sq, hsq]
    ring
  have hdiv_le : (log ((k : ℝ) + 1) + 2 * √(k : ℝ) * log (k : ℝ)) / (k : ℝ) ≤
      log 2 / (k : ℝ) + log (k : ℝ) / (k : ℝ) + 2 * (log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [add_div, hsqrt_eq]
    have hle1 : log ((k : ℝ) + 1) / (k : ℝ) ≤ (log 2 + log (k : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right hlog_add hk_pos.le
    rw [add_div] at hle1
    linarith
  have hdiv_lt : (log ((k : ℝ) + 1) + 2 * √(k : ℝ) * log (k : ℝ)) / (k : ℝ) < log 2 - 1 / 4 :=
    hdiv_le.trans_lt hk1
  have hmul_lt : log ((k : ℝ) + 1) + 2 * √(k : ℝ) * log (k : ℝ) < (log 2 - 1 / 4) * (k : ℝ) := by
    rwa [div_lt_iff₀ hk_pos] at hdiv_lt
  have hθ := Chebyshev.theta_ge k
  linarith

private lemma one_le_limsup :
    1 ≤ limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop := by
  set u : ℕ → EReal :=
    fun n => (∑ i ∈ range 1, (ω (n + i) : EReal)) * (log (log n) / log n)
  have hprim_tendsto : Tendsto primorial atTop atTop :=
    Filter.tendsto_atTop_mono (fun _ => le_primorial_self) tendsto_id
  have hcomp : limsup (u ∘ primorial) atTop ≤ limsup u atTop :=
    hprim_tendsto.limsup_comp_le_limsup
  set v : ℕ → ℝ := fun k => 1 + log (1 / 4 : ℝ) / log (k : ℝ)
  have hv_tendsto_real : Tendsto v atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => log (1 / 4 : ℝ) / log (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa [v] using tendsto_const_nhds.add h0
  have hv_tendsto : Tendsto (fun k : ℕ => (v k : EReal)) atTop (𝓝 (1 : EReal)) :=
    EReal.tendsto_coe.mpr hv_tendsto_real
  have h_ev : ∀ᶠ k : ℕ in atTop, (v k : EReal) ≤ (u ∘ primorial) k := by
    filter_upwards [eventually_quarter_le_theta, eventually_ge_atTop 5] with k hθ hk5
    show (v k : EReal) ≤ u (primorial k)
    dsimp only [u]
    rw [term_eq_coe]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_gt_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk_pos : 0 < log (k : ℝ) := Real.log_pos hk_gt_one
    have hlog_prim : log (primorial k : ℝ) = θ (k : ℝ) := by
      have h := Chebyshev.theta_eq_log_primorial (k : ℝ)
      rw [Nat.floor_natCast] at h
      exact h.symm
    have hq_gt_one : (1 : ℝ) < (1 / 4 : ℝ) * (k : ℝ) := by
      have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      linarith
    have hθ_gt_one : (1 : ℝ) < θ (k : ℝ) := hq_gt_one.trans_le hθ
    have hθ_pos : 0 < θ (k : ℝ) := by linarith
    have hlogθ_pos : 0 < log (θ (k : ℝ)) := Real.log_pos hθ_gt_one
    have hθ_le : θ (k : ℝ) ≤ (ω (primorial k) : ℝ) * log (k : ℝ) := by
      rw [omega_primorial]
      exact Chebyshev.theta_le_pi_mul_log k
    have hratio : 1 / log (k : ℝ) ≤ (ω (primorial k) : ℝ) / θ (k : ℝ) := by
      rw [div_le_div_iff₀ hlogk_pos hθ_pos, one_mul]
      exact hθ_le
    have hstep1 : log (θ (k : ℝ)) / log (k : ℝ) ≤
        (ω (primorial k) : ℝ) * (log (log (primorial k : ℝ)) / log (primorial k : ℝ)) := by
      rw [hlog_prim]
      have hmul := mul_le_mul_of_nonneg_left hratio hlogθ_pos.le
      calc log (θ (k : ℝ)) / log (k : ℝ)
          = log (θ (k : ℝ)) * (1 / log (k : ℝ)) := by ring
        _ ≤ log (θ (k : ℝ)) * ((ω (primorial k) : ℝ) / θ (k : ℝ)) := hmul
        _ = (ω (primorial k) : ℝ) * (log (θ (k : ℝ)) / θ (k : ℝ)) := by ring
    have hstep2 : v k ≤ log (θ (k : ℝ)) / log (k : ℝ) := by
      have hlog_q : log ((1 / 4 : ℝ) * (k : ℝ)) ≤ log (θ (k : ℝ)) :=
        Real.log_le_log (by linarith) hθ
      rw [Real.log_mul (by norm_num) hk_pos.ne'] at hlog_q
      have hdiv := div_le_div_of_nonneg_right hlog_q hlogk_pos.le
      have hv_eq : v k = (log (1 / 4 : ℝ) + log (k : ℝ)) / log (k : ℝ) := by
        dsimp only [v]
        field_simp [hlogk_pos.ne']
        ring
      rw [hv_eq]
      exact hdiv
    exact hstep2.trans hstep1
  calc (1 : EReal)
      = limsup (fun k : ℕ => (v k : EReal)) atTop := hv_tendsto.limsup_eq.symm
    _ ≤ limsup (u ∘ primorial) atTop :=
        Filter.limsup_le_limsup h_ev (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ limsup u atTop := hcomp

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_b_R2.H1 := by
  unfold OMA.R_Erdos890_erdos_890_parts_b_R2.H1
  exact le_antisymm limsup_le_one one_le_limsup
