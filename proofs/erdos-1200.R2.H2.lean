import OMAReductions.R_erdos_1200_R2

-- Credit: @Qwert-ly

open Filter Finset Real Chebyshev
open scoped Topology ArithmeticFunction

private noncomputable def logFac (n : ℕ) : ℝ := log (Nat.factorial n)

-- Sum the divisor identity for log over the factors of n!.
private theorem logFac_sum {n b : ℕ} (h : n ≤ b) :
    logFac n = ∑ d ∈ Ioc 0 b, ((n / d : ℕ) : ℝ) * Λ d := by
  have hd (i : ℕ) (hi : i ∈ range n) :
      (Ioc 0 b).filter (fun d => d ∣ i + 1) = (i + 1).divisors := by
    ext d
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · exact fun hd => ⟨hd.2, Nat.succ_ne_zero i⟩
    · rintro ⟨hd, _⟩
      have hi' : i + 1 ≤ b := (Nat.succ_le_of_lt (mem_range.mp hi)).trans h
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos i),
        (Nat.le_of_dvd (Nat.succ_pos i) hd).trans hi'⟩, hd⟩
  calc
    logFac n = ∑ i ∈ range n, log ((i + 1 : ℕ) : ℝ) := by
      rw [logFac, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
        Real.log_prod (fun i _ => by positivity)]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 b, if d ∣ i + 1 then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, hd i hi, ArithmeticFunction.vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

-- The coefficient of Λ d depends only on the quotient modulo 30.
private def weight30 (k : ℕ) : ℤ :=
  (k : ℤ) - ↑(k / 2 : ℕ) - ↑(k / 3 : ℕ) - ↑(k / 5 : ℕ) + ↑(k / 30 : ℕ)

private theorem weight30_cases (k : ℕ) : weight30 k = 0 ∨ weight30 k = 1 := by
  have table : ∀ i : Fin 30, weight30 i.val = 0 ∨ weight30 i.val = 1 := by decide
  have periodic : weight30 k = weight30 (k % 30) := by
    have h₂ : k / 2 = k % 30 / 2 + 15 * (k / 30) := by omega
    have h₃ : k / 3 = k % 30 / 3 + 10 * (k / 30) := by omega
    have h₅ : k / 5 = k % 30 / 5 + 6 * (k / 30) := by omega
    unfold weight30
    rw [h₂, h₃, h₅]
    omega
  rw [periodic]
  exact table ⟨k % 30, Nat.mod_lt k (by norm_num)⟩

private theorem weight30_one {m d : ℕ} (hd : d ∈ Ioc (5 * m) (30 * m)) :
    weight30 (30 * m / d) = 1 := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hd
  have hp : 0 < d := by omega
  have h₁ : 1 ≤ 30 * m / d := (Nat.le_div_iff_mul_le hp).2 (by simpa using hu)
  have h₆ : 30 * m / d < 6 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have table : ∀ i : Fin 6, 1 ≤ i.val → weight30 i.val = 1 := by decide
  exact table ⟨_, h₆⟩ h₁

private noncomputable def chebSum (m : ℕ) : ℝ :=
  logFac (30 * m) - logFac (15 * m) - logFac (10 * m) - logFac (6 * m) + logFac m

private theorem chebSum_eq (m : ℕ) :
    chebSum m = ∑ d ∈ Ioc 0 (30 * m), (weight30 (30 * m / d) : ℝ) * Λ d := by
  unfold chebSum
  rw [logFac_sum (le_refl (30 * m)),
    logFac_sum (show 15 * m ≤ 30 * m by omega),
    logFac_sum (show 10 * m ≤ 30 * m by omega),
    logFac_sum (show 6 * m ≤ 30 * m by omega),
    logFac_sum (show m ≤ 30 * m by omega),
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold weight30
  rw [Nat.div_right_comm _ d 2, Nat.div_right_comm _ d 3, Nat.div_right_comm _ d 5,
    Nat.div_right_comm _ d 30, show 30 * m / 2 = 15 * m by omega,
    show 30 * m / 3 = 10 * m by omega, show 30 * m / 5 = 6 * m by omega,
    show 30 * m / 30 = m by omega]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private theorem chebSum_bounds (m : ℕ) :
    psi ↑(30 * m : ℕ) - psi ↑(5 * m : ℕ) ≤ chebSum m ∧ chebSum m ≤ psi ↑(30 * m : ℕ) := by
  rw [chebSum_eq]
  simp only [psi, Nat.floor_natCast]
  constructor
  · rw [← sum_Ioc_consecutive (fun d => Λ d) (Nat.zero_le (5 * m))
      (show 5 * m ≤ 30 * m by omega), add_sub_cancel_left]
    calc
      _ = ∑ d ∈ Ioc (5 * m) (30 * m), (weight30 (30 * m / d) : ℝ) * Λ d := by
        refine sum_congr rfl fun d hd => ?_
        rw [weight30_one hd, Int.cast_one, one_mul]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
        intro d _ _
        rcases weight30_cases (30 * m / d) with h | h <;> simp [h]
  · refine sum_le_sum fun d _ => ?_
    rcases weight30_cases (30 * m / d) with h | h <;> simp [h]

-- After division by n, the logarithmic error in Stirling's formula vanishes.
private theorem logFac_limit :
    Tendsto (fun n : ℕ => logFac n / n - (log n - 1)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hs⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have h₁ : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) :=
    (hs.log ha.ne').div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := h₁.add (((tendsto_const_div_atTop_nhds_zero_nat (log 2)).add h₂).const_mul
    (1 / 2 : ℝ))
  simp only [add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change log (Stirling.stirlingSeq n) / n + 1 / 2 * (log 2 / n + log n / n) =
    logFac n / n - (log n - 1)
  unfold logFac
  rw [Stirling.log_stirlingSeq_formula, log_mul two_ne_zero hn',
    log_div hn' (exp_pos 1).ne', log_exp, sub_div, sub_div, mul_div_cancel_left₀ _ hn']
  ring

private theorem scaled_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => logFac (k * m) / m - k * (log m - 1))
      atTop (𝓝 ((k : ℝ) * log k)) := by
  have ht : Tendsto (fun m : ℕ => k * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hk) tendsto_id
  have h := ((logFac_limit.comp ht).add_const (log k)).const_mul (k : ℝ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hk' : (k : ℝ) ≠ 0 := by positivity
  change (k : ℝ) * (logFac (k * m) / ↑(k * m : ℕ) - (log ↑(k * m : ℕ) - 1) + log k) =
    logFac (k * m) / m - k * (log m - 1)
  rw [Nat.cast_mul, log_mul hk' (by positivity), mul_add, mul_sub,
    ← mul_div_assoc, mul_div_mul_left _ _ hk']
  ring

private noncomputable def chebSlope : ℝ :=
  30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6

private theorem chebSum_limit :
    Tendsto (fun m : ℕ => chebSum m / m) atTop (𝓝 chebSlope) := by
  have h := ((((scaled_limit (k := 30) (by decide)).sub
    (scaled_limit (k := 15) (by decide))).sub (scaled_limit (k := 10) (by decide))).sub
    (scaled_limit (k := 6) (by decide))).add (scaled_limit (k := 1) (by decide))
  simp only [Nat.cast_ofNat, Nat.cast_one, log_one, one_mul, add_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  unfold chebSum
  ring

private theorem slope_bounds : 27.4 < chebSlope ∧ chebSlope < 29 := by
  have h₆ : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have h₁₀ : log 10 = log 2 + log 5 := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    norm_num
  have h₁₅ : log 15 = log 3 + log 5 := by
    rw [← log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    norm_num
  have h₃₀ : log 30 = log 6 + log 5 := by
    rw [← log_mul (by norm_num : (6 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    norm_num
  have hl : log 4 + log 6 ≤ log 5 + log 5 := by
    rw [← log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (6 : ℝ) ≠ 0),
      ← log_mul (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    exact log_le_log (by norm_num) (by norm_num)
  have hu : log 5 ≤ log 6 := log_le_log (by norm_num) (by norm_num)
  rw [log_four_eq, h₆] at hl
  rw [h₆] at hu
  unfold chebSlope
  rw [h₃₀, h₁₅, h₁₀, h₆]
  constructor
  · linarith only [hl, log_two_gt_d9, log_three_gt_d9]
  · linarith only [hu, log_two_lt_d9, log_three_lt_d9]

private theorem prime_power_error :
    ∀ᶠ n : ℕ in atTop, psi n - theta n ≤ (n : ℝ) / 100 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (100 * C))] with n hn
  have h := mul_le_mul_of_nonneg_right hn (sqrt_nonneg (n : ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h
  linarith only [h, hC n]

-- One application of the upper bound at 5m suffices for the tail.
private theorem theta_bounds :
    ∀ᶠ m : ℕ in atTop, 27 * (m : ℝ) ≤ theta ↑(30 * m : ℕ) ∧
      theta ↑(30 * m : ℕ) ≤ 37 * (m : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp prime_power_error
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ),
    chebSum_limit.eventually (lt_mem_nhds slope_bounds.1),
    chebSum_limit.eventually (gt_mem_nhds slope_bounds.2)] with m hm hm₀ hl hu
  have hm' : 0 < (m : ℝ) := by positivity
  have hl' := (lt_div_iff₀ hm').mp hl
  have hu' := (div_lt_iff₀ hm').mp hu
  obtain ⟨h₁, h₂⟩ := chebSum_bounds m
  have e₁ := hN (30 * m) (by omega)
  have e₂ := hN (5 * m) (by omega)
  have t := theta_le_log4_mul_x (show (0 : ℝ) ≤ ↑(5 * m : ℕ) by positivity)
  rw [log_four_eq] at t
  have t' := mul_le_mul_of_nonneg_right log_two_lt_d9.le hm'.le
  have h₃ := theta_le_psi (↑(30 * m : ℕ))
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂ e₁ e₂ t h₃ ⊢
  constructor
  · linarith only [h₂, e₁, hl', hm']
  · linarith only [h₁, h₃, e₂, hu', t, t', hm']

private theorem interval_bound {a b x : ℕ} (hab : a ≤ b) (hbx : b < x) (hxa : x ≤ 2 * a) :
    theta b - theta a ≤
      (((range x).filter fun p => p.Prime ∧ x < 2 * p).card : ℝ) * log x := by
  let S := (range x).filter fun p => p.Prime ∧ x < 2 * p
  have he : theta b - theta a = ∑ p ∈ Ioc a b with p.Prime, log p := by
    simp only [theta, Nat.floor_natCast, sum_filter]
    rw [← sum_Ioc_consecutive (fun p : ℕ => if p.Prime then log p else 0)
      (Nat.zero_le a) hab, add_sub_cancel_left]
  rw [he]
  calc
    _ ≤ ∑ p ∈ S, log p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hpr⟩ := mem_filter.mp hp
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hbx), hpr, by omega⟩
      · exact fun p _ _ => log_natCast_nonneg p
    _ ≤ S.card • log x := by
      refine sum_le_card_nsmul S _ _ fun p hp => ?_
      obtain ⟨hp, hpr, _⟩ := mem_filter.mp hp
      exact log_le_log (Nat.cast_pos.mpr hpr.pos) (Nat.cast_le.mpr (mem_range.mp hp).le)
    _ = _ := nsmul_eq_mul _ _

theorem OMA.solution : OMA.R_erdos_1200_R2.H2 := by
  unfold OMA.R_erdos_1200_R2.H2
  obtain ⟨N, hN⟩ := eventually_atTop.mp theta_bounds
  filter_upwards [eventually_ge_atTop (60 * N + 1801)] with x hx
  -- The interval (30(m + 1), 60m] lies inside (x/2, x).
  let m := (x - 1) / 60
  have hm : N ≤ m ∧ 30 ≤ m := by unfold m; omega
  have hb : 60 * m < x := by unfold m; omega
  have ha : x ≤ 2 * (30 * (m + 1)) := by unfold m; omega
  have hl := (hN (2 * m) (by omega)).1
  have hu := (hN (m + 1) (by omega)).2
  rw [show 30 * (2 * m) = 60 * m by omega, Nat.cast_mul, Nat.cast_ofNat] at hl
  rw [Nat.cast_add, Nat.cast_one] at hu
  have hgap : (x : ℝ) / 4 < theta ↑(60 * m : ℕ) - theta ↑(30 * (m + 1) : ℕ) := by
    have hm' : 30 ≤ (m : ℝ) := by exact_mod_cast hm.2
    have hx' : (x : ℝ) ≤ 60 * (m + 1 : ℝ) := by
      exact_mod_cast (show x ≤ 60 * (m + 1) by omega)
    linarith only [hl, hu, hm', hx']
  have hab : 30 * (m + 1) ≤ 60 * m := by omega
  have h := hgap.trans_le (interval_bound hab hb ha)
  have hx' : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (log_pos hx'))).mpr
  linarith only [h]
