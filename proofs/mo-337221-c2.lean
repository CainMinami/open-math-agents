import OMAStatements.S_mo_337221_c2

open PowerSeries Finset
namespace OMA.S_mo_337221_c2

variable {f g : PowerSeries ℚ}

private theorem profile (a : PowerSeries ℚ) (n j : ℕ) :
    blocks a n j = coeff n (a ^ j) := (coeff_pow j n a).symm

private theorem diagonal (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (f ^ n) = (coeff 1 f) ^ n := by
  obtain ⟨a, rfl⟩ := X_dvd_iff.mpr hf
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_pow]
  have h : coeff 1 (X * a) = constantCoeff a := by
    simpa only [pow_one, zero_add, coeff_zero_eq_constantCoeff] using
      coeff_X_pow_mul a 1 0
  rw [h]

private theorem chain_eq (hf : constantCoeff f = 0) (hu : coeff 1 f ≠ 0)
    (hg : subst f g = X) (j n : ℕ) : chains f j n = coeff n (g ^ j) := by
  have hs := HasSubst.of_constantCoeff_zero hf
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := coeff_subst' hs (g ^ j) n
    rw [subst_pow hs, hg, coeff_X_pow, finsum_eq_sum_of_support_subset _
      (s := range (n+1)) (by
        intro i hi
        rw [mem_coe, mem_range]
        by_contra! h
        apply hi
        change coeff i (g ^ j) • coeff n (f ^ i) = (0 : ℚ)
        obtain ⟨a, ha⟩ := X_dvd_iff.mpr hf
        rw [ha, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]),
      sum_range_succ, diagonal hf] at e
    simp only [smul_eq_mul] at e
    rw [chains, div_eq_iff (pow_ne_zero n hu), e]
    have he : (∑ i ∈ range n, if _h : i < n then blocks f n i * chains f j i else 0) =
        ∑ i ∈ range n, coeff i (g ^ j) * coeff n (f ^ i) := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [dif_pos lt, profile, ih i lt, mul_comm]
    rw [he, add_sub_cancel_left]

private theorem moments (h : ∀ j n, chains f j n = coeff n (g ^ j)) (j : ℕ) :
    moment f j = C ((j.factorial : ℚ)⁻¹) * g ^ j := by
  unfold moment
  congr 1
  ext n
  rw [coeff_mk, h]

private theorem mark (h : ∀ j n, chains f j n = coeff n (g ^ j)) (j : ℕ) :
    derivative ℚ (moment f (j+1)) = derivative ℚ g * moment f j := by
  rw [moments h, moments h, Derivation.leibniz, derivative_C, smul_zero, add_zero,
    Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  have hc : C (((j+1).factorial : ℚ)⁻¹) * ((↑(j+1) : PowerSeries ℚ)) =
      C ((j.factorial : ℚ)⁻¹) := by
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [← mul_assoc, hc]
  ring

private theorem connected (h : ∀ j n, chains f j n = coeff n (g ^ j)) (j : ℕ) :
    pointed f j = if j = 1 then derivative ℚ g else 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [pointed]
    match j with
    | 0 => simp [moments h]
    | 1 => simp [moments h, ih 0 (by decide)]
    | k+2 =>
      rw [mark h, sum_eq_single 1]
      · rw [dif_pos (by omega), ih 1 (by omega), if_pos rfl, show k + 2 - 1 = k + 1 by omega,
          sub_self, if_neg (by omega)]
      · intro i hi hne
        have lt := mem_range.mp hi
        rw [dif_pos lt, ih i lt, if_neg hne, zero_mul]
      · simp

end OMA.S_mo_337221_c2
open OMA.S_mo_337221_c2

theorem OMA.solution : type_of% @OMA.S_mo_337221_c2.main := by
  intro f hf hu
  let u := isUnit_iff_ne_zero.mpr hu
  let g := f.substInvOfIsUnit u
  have hg : subst f g = X := subst_substInvOfIsUnit_left f hf u
  have h := chain_eq hf hu hg
  refine ⟨g, constantCoeff_substInvOfIsUnit f u, hg, subst_substInvOfIsUnit_right f hf u,
    fun n j => (h j n).trans (profile g n j).symm, ?_⟩
  intro n j
  rw [connected h]
  split
  · rw [coeff_derivative, mul_div_cancel_right₀ _ (by positivity)]
  · simp
