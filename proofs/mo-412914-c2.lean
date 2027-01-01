import OMAStatements.S_mo_412914_c2

open OMA.S_mo_412914_c2 Finset Filter Real

private lemma monoX : Monotone X := by
  intro i j h
  unfold X
  exact_mod_cast Nat.monotone_primeCounting h

private lemma upper : ∀ᶠ n : ℕ in atTop, X n ≤ 4 * n / log n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with n h hn
  rw [Nat.floor_natCast] at h
  apply h.trans
  have hlog := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)])
      (by positivity)) hlog.le

private lemma lower (t : ℕ) (ht : 100 ≤ t) :
    (t : ℝ) / 4 / log t ≤ X t := by
  have ht' : (100 : ℝ) ≤ t := by exact_mod_cast ht
  have h := log_le_sub_one_of_pos (show 0 < ((t : ℝ) + 1) / 8 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  apply le_trans _ (Chebyshev.pi_ge t)
  apply div_le_div_of_nonneg_right _ (log_pos (by linarith : 1 < (t : ℝ))).le
  nlinarith [log_two_gt_d9, log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

private lemma variance (n : ℕ) (hn : 0 < (n : ℝ)) :
    -covariance n = (∑ i ∈ range n, (X (i+1) - mean n X)^2) / n := by
  have hy : mean n (Y n) = X n - mean n X := by
    simp only [mean, Y, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  unfold covariance
  rw [hy]
  unfold mean
  rw [← neg_div, ← sum_neg_distrib]
  apply congrArg (· / (n : ℝ))
  apply sum_congr rfl
  intro i _
  unfold Y
  ring

private lemma blockBound (n m s : ℕ) (hs : s + m ≤ n) (d : ℝ)
    (h : ∀ i ∈ Ico s (s+m), d^2 ≤ (X (i+1) - mean n X)^2) :
    (m : ℝ) * d^2 ≤ ∑ i ∈ range n, (X (i+1) - mean n X)^2 := by
  calc
    _ = ∑ _i ∈ Ico s (s+m), d^2 := by simp
    _ ≤ ∑ i ∈ Ico s (s+m), (X (i+1) - mean n X)^2 := sum_le_sum h
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_Ico, mem_range] at *
        omega
      · intros
        positivity

private lemma separated (n m t : ℕ) (hn : 100000 ≤ n)
    (hm : m = n / 128) (ht : t = n / 2)
    (hu : X m ≤ 4 * m / log m) :
    X m + 2 * ((n : ℝ) / log n / 128) ≤ X t := by
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ht1 : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hmn : (128 : ℝ) * m ≤ n := by exact_mod_cast (show 128*m ≤ n by omega)
  have hnm : (n : ℝ) ≤ 256 * m := by exact_mod_cast (show n ≤ 256*m by omega)
  have hm2 : (256 : ℝ) ≤ m := by exact_mod_cast (show 256 ≤ m by omega)
  have hnt : (n : ℝ) ≤ 3 * t := by exact_mod_cast (show n ≤ 3*t by omega)
  have hl := log_le_log (by linarith : 0 < (n : ℝ))
    (show (n : ℝ) ≤ (m : ℝ)^2 by nlinarith)
  rw [log_pow, Nat.cast_ofNat] at hl
  have hlt := log_le_log (by linarith : 0 < (t : ℝ))
    (show (t : ℝ) ≤ n by exact_mod_cast (show t ≤ n by omega))
  have hln := log_pos hn1
  have hlm := log_pos hm1
  have hsmall : X m * log n ≤ (n : ℝ) / 16 := by
    calc
      _ ≤ X m * (2 * log m) := mul_le_mul_of_nonneg_left hl (by unfold X; positivity)
      _ ≤ _ := by linarith [(le_div_iff₀ hlm).mp hu]
  have hlarge : (n : ℝ) / 12 ≤ X t * log n := by
    have l := (div_le_iff₀ (log_pos ht1)).mp (lower t (by omega))
    exact le_trans (by linarith : (n : ℝ) / 12 ≤ X t * log t)
      (mul_le_mul_of_nonneg_left hlt (by unfold X; positivity))
  apply le_of_mul_le_mul_right _ hln
  rw [add_mul, mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hln.ne']
  linarith

private lemma varianceUpper (n : ℕ) (hn : 0 < (n : ℝ)) :
    -covariance n ≤ (X n)^2 := by
  have hx : ∀ i ∈ range n, X (i+1) ≤ X n :=
    fun i hi => monoX (mem_range.mp hi)
  have h0 : 0 ≤ mean n X := by unfold mean X; positivity
  have h1 : mean n X ≤ X n := by
    apply (div_le_iff₀ hn).mpr
    simpa [mul_comm] using (sum_le_sum hx)
  rw [variance n hn, div_le_iff₀ hn]
  calc
    _ ≤ ∑ _i ∈ range n, (X n)^2 := by
      apply sum_le_sum
      intro i hi
      have hi0 : 0 ≤ X (i+1) := by unfold X; positivity
      exact sq_le_sq' (by linarith) (by linarith [hx i hi])
    _ = _ := by simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_412914_c2.main := by
  refine ⟨1 / (256 * 128^2), 16, by norm_num, by norm_num, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 upper
  filter_upwards [eventually_ge_atTop (100000 + 128*N)] with n hn
  let m := n / 128
  let t := n / 2
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < (n : ℝ) := by linarith
  let R := (n : ℝ) / log n
  have hr : 0 ≤ R := div_nonneg hp.le (log_pos hn1).le
  constructor
  · have gap : X m + 2 * (R / 128) ≤ X t :=
      separated n m t (by omega) rfl rfl (hN m (by unfold m; omega))
    have hblock : (m : ℝ) * (R / 128)^2 ≤ ∑ i ∈ range n, (X (i+1) - mean n X)^2 := by
      by_cases h : X m + R / 128 ≤ mean n X
      · apply blockBound n m 0 (by unfold m; omega)
        intro i hi
        have hi' := monoX (show i+1 ≤ m by have := (mem_Ico.mp hi).2; omega)
        nlinarith [sq_nonneg (X (i+1) - mean n X + R / 128),
          mul_nonpos_of_nonpos_of_nonneg
            (show X (i+1) - mean n X + R / 128 ≤ 0 by linarith) hr]
      · apply blockBound n m t (by unfold m t; omega)
        intro i hi
        have hi' := monoX (show t ≤ i+1 by have := (mem_Ico.mp hi).1; omega)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [variance n hp, le_div_iff₀ hp]
    have hnm : (n : ℝ) ≤ 256 * m := by
      exact_mod_cast (show n ≤ 256*m by unfold m; omega)
    apply le_trans _ hblock
    change 1 / (256 * 128^2) * R^2 * n ≤ _
    linarith [mul_le_mul_of_nonneg_right hnm (sq_nonneg R)]
  · apply (varianceUpper n hp).trans
    have hu : X n ≤ 4 * R := by
      unfold R
      rw [← mul_div_assoc]
      exact hN n (by omega)
    exact (pow_le_pow_left₀ (by unfold X; positivity) hu 2).trans
      (by change (4 * R)^2 ≤ 16 * R^2; exact le_of_eq (by ring))
