import OMAStatements.S_wp_simple_continued_fraction_c2
open OMA.S_wp_simple_continued_fraction_c2 Filter Topology Finset Real

private theorem digit_pos {x : ℝ} (hx : Irrational x) (i : ℕ) : 0 < digit x i := by
  have step (y : ℝ) (hy : Irrational y) :
      Irrational (Int.fract y)⁻¹ ∧ 1 < (Int.fract y)⁻¹ := by
    have hp := Int.fract_pos.mpr (hy.ne_int _)
    exact ⟨(hy.sub_intCast ⌊y⌋).inv, (one_lt_inv₀ hp).mpr (Int.fract_lt_one y)⟩
  have H : Irrational (tail x i) ∧ 1 < tail x i := by
    induction i with
    | zero => exact step x hx
    | succ n ih => exact step _ ih.1
  unfold digit
  linarith [H.2, Int.lt_floor_add_one (tail x i)]

private theorem blocks (D : ℕ → ℝ) :
    Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |D n - D (n / 2)| ≤ ε * n := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / 2) (by positivity))
    have bound (k : ℕ) (hk : N ≤ k) (hp : 0 < k) : |D k| < ε / 2 * k := by
      have H := hN k hk
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at H
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mp H
    filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
    have hn' : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    refine (abs_sub _ _).trans ?_
    nlinarith [bound n (by omega) (by omega), bound (n/2) (by omega) (by omega)]
  · intro h ε he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / 4) (by positivity))
    obtain ⟨j, _, hj⟩ := exists_max_image (range (N+1)) (fun i => |D i|)
      ⟨0, mem_range.mpr (by omega)⟩
    have bound (n : ℕ) : |D n| ≤ |D j| + ε / 2 * n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ N
        · exact (hj n (mem_range.mpr (by omega))).trans (le_add_of_nonneg_right (by positivity))
        have hh : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by
          exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
        have ht := abs_add_le (D n - D (n/2)) (D (n/2))
        rw [sub_add_cancel] at ht
        nlinarith [ih (n/2) (by omega), hN n (by omega)]
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop (|D j| / (ε / 2)))] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    have H := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hn'
    linarith [bound n]

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction_c2.main := by
  intro x hx
  let D := fun n : ℕ => ∑ i ∈ range n, (log (digit x i) - logK)
  let G := fun n : ℕ => (∏ i ∈ range n, digit x i) ^ (1 / (n : ℝ))
  have eqn (n : ℕ) (hn : 0 < n) : log (G n) - logK = D n / n := by
    have h : (n : ℝ) ≠ 0 := by positivity
    unfold G D
    rw [log_rpow (prod_pos fun i _ => digit_pos hx i),
      log_prod (fun i _ => (digit_pos hx i).ne'), sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul]
    field_simp
    <;> ring
  have b := blocks D
  have diff (n : ℕ) : D n - D (n/2) =
      ∑ i ∈ Ico (n/2) n, (log (digit x i) - logK) := by
    unfold D
    exact sub_eq_of_eq_add' (sum_range_add_sum_Ico _ (Nat.div_le_self n 2)).symm
  simp_rw [diff] at b
  rw [← b]
  change Tendsto G atTop (𝓝 (exp logK)) ↔ _
  constructor
  · intro h
    have H := (h.log (exp_pos logK).ne').sub (tendsto_const_nhds (x := logK))
    rw [log_exp, sub_self] at H
    exact H.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn using eqn n hn)
  · intro h
    have H := (h.add (tendsto_const_nhds (x := logK))).rexp
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change exp (D n / n + logK) = G n
    rw [← eqn n hn, sub_add_cancel, exp_log]
    exact Real.rpow_pos_of_pos (prod_pos fun i _ => digit_pos hx i) _
