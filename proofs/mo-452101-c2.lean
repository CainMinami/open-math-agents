import OMAStatements.S_mo_452101_c2
open OMA.S_mo_452101_c2

private theorem expandTerm (x y : ℂ) (hx : x ≠ 0)
    (h : ∀ n : ℕ, x^(n+1) ≠ y^(n+1)) (n : ℕ) :
    let q := y / x
    term q q (q^2) q x⁻¹ n = series x y n * (x-y) := by
  let q := y / x
  have hq (k : ℕ) : 1 - q^(k+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [q]
    rw [div_pow]
    exact fun e => h k (by simpa using (eq_div_iff (pow_ne_zero _ hx)).mp e)
  have hp : poch q q n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    rw [mul_comm q, ← pow_succ]
    exact hq k
  have ht : poch q q n * (1 - q^(n+1)) = (1-q) * poch (q^2) q n := by
    clear hp
    induction n with
    | zero => simp [poch]
    | succ k ih =>
      simp only [poch, Finset.prod_range_succ] at ih ⊢
      rw [show q * q^k = q^(k+1) by ring, ih,
          show q^2 * q^k = q^(k+1+1) by ring]
      ring
  have hc : poch (q^2) q n ≠ 0 := by
    intro e
    rw [e, mul_zero] at ht
    exact mul_ne_zero hp (hq n) ht
  change term q q (q^2) q x⁻¹ n = _
  unfold term
  rw [mul_div_mul_right _ _ hp, show poch q q n / poch (q^2) q n =
      (1-q) / (1-q^(n+1)) from (div_eq_div_iff hc (hq n)).mpr ht]
  dsimp [q, series]
  rw [div_pow, inv_pow, one_sub_div hx, one_sub_div (pow_ne_zero _ hx), div_div_div_comm,
      pow_succ x]
  field_simp

private theorem orderedSum (x y : ℂ) (hx : 1 < ‖x‖) (hy : ‖y‖ < ‖x‖) :
    Summable (fun n => ‖series x y n‖) ∧ HasSum (series x y) (value x y) := by
  have px := lt_trans zero_lt_one hx
  have d := sub_pos.mpr hy
  have bound (n : ℕ) : ‖x‖^n * (‖x‖ - ‖y‖) ≤ ‖x^(n+1) - y^(n+1)‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_pow, norm_pow, pow_succ, pow_succ, mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg y) hy.le n) (norm_nonneg y)) _
  have h (n : ℕ) : x^(n+1) ≠ y^(n+1) :=
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (bound n)))
  have s : Summable (fun n => ‖series x y n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one (inv_nonneg.mpr px.le) (inv_lt_one_of_one_lt₀ hx)).div_const
        (‖x‖ - ‖y‖))
    intro n
    simpa only [series, norm_inv, div_eq_mul_inv, one_mul, inv_pow, mul_inv] using
      (one_div_le_one_div_of_le (by positivity) (bound n))
  refine ⟨s, ?_⟩
  have hv : value x y = ∑' n, series x y n := by
    unfold value phi
    dsimp only
    simp_rw [expandTerm x y (norm_pos_iff.mp px) h]
    rw [tsum_mul_right, mul_div_cancel_right₀ _ (sub_ne_zero.mpr
      (fun e => hy.ne (congrArg norm e.symm)))]
  rw [hv]
  exact s.of_norm.hasSum

theorem OMA.solution : type_of% @OMA.S_mo_452101_c2.main := by
  intro x y hx hy _
  constructor
  · intro hn
    split
    · rename_i h
      exact orderedSum x y hx h
    · rename_i h
      obtain ⟨s, t⟩ := orderedSum y x hy (lt_of_le_of_ne (le_of_not_gt h) hn)
      have e : series x y = fun n => -series y x n := by
        funext n
        simp only [series, ← div_neg, neg_sub]
      rw [e]
      exact ⟨by simpa using s, t.neg⟩
  · intro he
    constructor
    · rintro ⟨a,b⟩
      have e := congrArg (fun r : ℝ => r^2) he
      simp only [Complex.sq_norm, Complex.normSq_apply, a,b, zero_mul, add_zero] at e
      apply Complex.ext <;> simp [pow_two, a,b,e]
    · intro h N
      dsimp only
      simp_rw [expandTerm x y (norm_pos_iff.mp (lt_trans zero_lt_one hx)) h]
      rw [← Finset.sum_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (by simpa using h 0))]
