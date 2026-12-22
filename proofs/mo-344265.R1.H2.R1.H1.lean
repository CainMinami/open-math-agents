import OMAReductions.R_mo_344265_R1_H2_R1
import Mathlib

open Filter OMA.S_mo_344265

theorem OMA.solution : OMA.R_mo_344265_R1_H2_R1.H1 := by
  rintro s a b z hs ⟨hz_pos, hcases⟩ hconv
  have hzr : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hc_nonneg : ∀ n : ℕ, 0 ≤
      ((ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ n).eval 1) ^ 3) := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      have hk := OMA.R_mo_344265_R1.pochhammer_ratio_ge hs (Nat.succ_pos k)
      exact le_trans (by positivity) hk
  have hc1_pos : 0 <
      ((ascPochhammer ℝ 1).eval (1 / 2) *
        (ascPochhammer ℝ 1).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ 1).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ 1).eval 1) ^ 3) :=
    lt_of_lt_of_le (by norm_num) (OMA.R_mo_344265_R1.pochhammer_ratio_ge hs le_rfl)
  have hterm_re : ∀ n : ℕ, (summand s a b z n).re =
      ((ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ n).eval 1) ^ 3) * (z : ℝ) ^ n * (b.re * (n : ℝ) + a.re) := by
    intro n
    rw [OMA.R_mo_344265_R1.summand_eq_real_mul]
    have hzc : (z : ℂ) ^ n = (((z : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hzc, mul_right_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simp [Complex.add_re, Complex.mul_re]
  have hterm_im : ∀ n : ℕ, (summand s a b z n).im =
      ((ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ n).eval 1) ^ 3) * (z : ℝ) ^ n * (b.im * (n : ℝ) + a.im) := by
    intro n
    rw [OMA.R_mo_344265_R1.summand_eq_real_mul]
    have hzc : (z : ℂ) ^ n = (((z : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hzc, mul_right_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
    simp [Complex.add_im, Complex.mul_im]
  have hlim_eq : (1 / (Real.pi : ℂ)) = (((1 / Real.pi : ℝ) : ℂ)) := by push_cast; rfl
  rcases hcases with ⟨hbre, hare⟩ | ⟨hbim, haim, hne⟩ | ⟨hbim, haim, hne⟩
  · have hre_conv : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, summand s a b z n).re)
        atTop (nhds (1 / Real.pi)) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hconv
      rwa [hlim_eq, Complex.ofReal_re] at h
    have hle0 : ∀ N : ℕ, (∑ n ∈ Finset.range N, summand s a b z n).re ≤ 0 := by
      intro N
      rw [Complex.re_sum]
      refine Finset.sum_nonpos fun n _ => ?_
      rw [hterm_re n]
      have hw : 0 ≤ ((ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
          (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
          ((ascPochhammer ℝ n).eval 1) ^ 3) * (z : ℝ) ^ n :=
        mul_nonneg (hc_nonneg n) (pow_nonneg hzr.le n)
      have hv : b.re * (n : ℝ) + a.re ≤ 0 := by
        have : b.re * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbre (Nat.cast_nonneg n)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hw hv
    have hlim_le : (1 / Real.pi : ℝ) ≤ 0 :=
      le_of_tendsto hre_conv (Eventually.of_forall hle0)
    have hpi_pos : (0 : ℝ) < 1 / Real.pi := div_pos one_pos Real.pi_pos
    linarith
  · have him_conv : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, summand s a b z n).im)
        atTop (nhds 0) := by
      have h := Complex.continuous_im.continuousAt.tendsto.comp hconv
      rwa [hlim_eq, Complex.ofReal_im] at h
    let δ : ℝ := ((ascPochhammer ℝ 1).eval (1 / 2) *
        (ascPochhammer ℝ 1).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ 1).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ 1).eval 1) ^ 3) * (z : ℝ) * (b.im + a.im)
    have hba_pos : 0 < b.im + a.im := by
      rcases hne with hb0 | ha0
      · have : 0 < b.im := lt_of_le_of_ne hbim (Ne.symm hb0)
        linarith
      · have : 0 < a.im := lt_of_le_of_ne haim (Ne.symm ha0)
        linarith
    have hδ_pos : 0 < δ := mul_pos (mul_pos hc1_pos hzr) hba_pos
    have hge : ∀ᶠ N : ℕ in atTop, δ ≤ (∑ n ∈ Finset.range N, summand s a b z n).im := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [Complex.im_sum]
      have hmem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hsingle : (summand s a b z 1).im ≤ ∑ n ∈ Finset.range N, (summand s a b z n).im := by
        refine Finset.single_le_sum (f := fun n : ℕ => (summand s a b z n).im) (fun n _ => ?_) hmem
        rw [hterm_im n]
        have hw : 0 ≤ ((ascPochhammer ℝ n).eval (1 / 2) *
            (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
            (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
            ((ascPochhammer ℝ n).eval 1) ^ 3) * (z : ℝ) ^ n :=
          mul_nonneg (hc_nonneg n) (pow_nonneg hzr.le n)
        have hv : 0 ≤ b.im * (n : ℝ) + a.im := add_nonneg (mul_nonneg hbim (Nat.cast_nonneg n)) haim
        exact mul_nonneg hw hv
      have h1_eq : (summand s a b z 1).im = δ := by
        rw [hterm_im 1]
        simp [δ]
      linarith
    have hlim_ge : δ ≤ 0 := ge_of_tendsto him_conv hge
    linarith
  · have him_conv : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, summand s a b z n).im)
        atTop (nhds 0) := by
      have h := Complex.continuous_im.continuousAt.tendsto.comp hconv
      rwa [hlim_eq, Complex.ofReal_im] at h
    let δ : ℝ := ((ascPochhammer ℝ 1).eval (1 / 2) *
        (ascPochhammer ℝ 1).eval (1 / (s : ℝ)) *
        (ascPochhammer ℝ 1).eval (1 - 1 / (s : ℝ)) /
        ((ascPochhammer ℝ 1).eval 1) ^ 3) * (z : ℝ) * (b.im + a.im)
    have hba_neg : b.im + a.im < 0 := by
      rcases hne with hb0 | ha0
      · have : b.im < 0 := lt_of_le_of_ne hbim hb0
        linarith
      · have : a.im < 0 := lt_of_le_of_ne haim ha0
        linarith
    have hδ_neg : δ < 0 := mul_neg_of_pos_of_neg (mul_pos hc1_pos hzr) hba_neg
    have hle : ∀ᶠ N : ℕ in atTop, (∑ n ∈ Finset.range N, summand s a b z n).im ≤ δ := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [Complex.im_sum]
      have hmem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hsub : ∑ n ∈ (Finset.range N).erase 1, (summand s a b z n).im ≤ 0 := by
        refine Finset.sum_nonpos fun n _ => ?_
        rw [hterm_im n]
        have hw : 0 ≤ ((ascPochhammer ℝ n).eval (1 / 2) *
            (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
            (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) /
            ((ascPochhammer ℝ n).eval 1) ^ 3) * (z : ℝ) ^ n :=
          mul_nonneg (hc_nonneg n) (pow_nonneg hzr.le n)
        have hv : b.im * (n : ℝ) + a.im ≤ 0 := by
          have : b.im * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbim (Nat.cast_nonneg n)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hw hv
      have hsplit := (Finset.add_sum_erase (Finset.range N) (fun n => (summand s a b z n).im) hmem).symm
      have h1_eq : (summand s a b z 1).im = δ := by
        rw [hterm_im 1]
        simp [δ]
      linarith
    have hlim_le : (0 : ℝ) ≤ δ := le_of_tendsto him_conv hle
    linarith
