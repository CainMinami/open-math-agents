import OMAStatements.S_mo_370501_c2

open PowerSeries Filter Topology OMA.S_mo_370501_c2
open scoped PowerSeries

private theorem analytic_regular : AnalyticAt ℂ regular 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s ≠ 1 := hs
    have hd : DifferentiableAt ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) s :=
      (differentiableAt_riemannZeta h).sub
        ((differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr h))
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    exact if_neg hz
  · rw [continuousAt_iff_punctured_nhds, show regular 1 = (Real.eulerMascheroniConstant : ℂ)
      by simp [regular]]
    apply tendsto_riemannZeta_sub_one_div.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (if_neg (show z ≠ 1 from hz)).symm

private theorem sign_sq (n : ℕ) : (-1 : ℂ)^n * (-1)^n = 1 := by
  rw [← mul_pow]
  simp

private theorem table_correct (Q : ℂ⟦X⟧) (h0 : constantCoeff Q = 0)
    (hi : reciprocal.subst Q = X) (n k : ℕ) :
    coeff n (Q^k) = MvPolynomial.aeval stieltjes (row n k) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hd : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff, D, coeff_mk]
    simp [weight]
  have he : D * reciprocal = X := by
    rw [reciprocal, mul_left_comm, PowerSeries.mul_inv_cancel D (by simp [hd]), mul_one]
  have hq : X * D.subst Q = Q := by
    rw [mul_comm, ← hi, ← subst_mul hs, he, subst_X hs]
  induction n generalizing k with
  | zero =>
    cases k <;> simp [row, coeff_zero_eq_constantCoeff, h0]
  | succ n ih =>
    cases k with
    | zero => simp [row, coeff_one]
    | succ k =>
      have hp : Q^(k+1) = X * (D * X^k).subst Q := by
        rw [subst_mul hs, subst_pow hs, subst_X hs, ← mul_assoc, hq, pow_succ']
      rw [hp, coeff_succ_X_mul, coeff_subst' hs, row, map_sum]
      rw [finsum_eq_sum_of_support_subset _ (s :=
          (Finset.range (n+1)).image (fun j => j+k))]
      · rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_mul_X_pow, ih, map_mul, D, coeff_mk, smul_eq_mul]
      · intro d hd'
        change coeff d (D * X^k) • coeff n (Q^d) ≠ 0 at hd'
        have hk : k ≤ d := by
          by_contra h
          simp [coeff_mul_X_pow', h] at hd'
        have hn : d ≤ n := by
          by_contra! h
          have hz : coeff n (Q^d) = 0 := coeff_of_lt_order n
            (lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero d h0))
          simp [hz] at hd'
        exact Finset.mem_image.mpr ⟨d-k, Finset.mem_range.mpr (by omega), by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_370501_c2.main := by
  refine ⟨analytic_regular, ?_, ?_⟩
  · intro n
    rw [D, coeff_mk, weight, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simp only [stieltjes, eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast]
    rw [div_mul_eq_mul_div, ← mul_assoc, sign_sq, one_mul]
  · have h0 : constantCoeff reciprocal = 0 := by simp [reciprocal]
    have h1 : IsUnit (coeff 1 reciprocal) := by
      rw [reciprocal, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv,
        ← coeff_zero_eq_constantCoeff, D, coeff_mk]
      simp [weight]
    let Q := reciprocal.substInvOfIsUnit h1
    have hz : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit reciprocal h1
    have hi := subst_substInvOfIsUnit_right reciprocal h0 h1
    have ht := table_correct Q hz hi
    refine ⟨Q, hi, subst_substInvOfIsUnit_left reciprocal h0 h1, ?_, ht, ?_⟩
    · rw [coeff_zero_eq_constantCoeff, hz]
    · intro n
      rw [f, map_mul, MvPolynomial.aeval_C, ← ht, pow_one]
      simp only [eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
        Rat.cast_natCast]
      rw [← mul_assoc, ← mul_assoc, sign_sq, one_mul, mul_comm, mul_div_cancel_right₀]
      exact_mod_cast n.factorial_ne_zero
