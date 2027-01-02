import OMAStatements.S_mo_251013_c2
import Mathlib

namespace OMA.S_mo_251013_c2

open Filter MeasureTheory
open scoped Topology

private lemma tendsto_norm_zeta_one_add_mul (d : ℝ) (hd : d = 1 ∨ d = -1) :
    Tendsto (fun h : ℝ => ‖riemannZeta ((1 + d * h : ℝ) : ℂ)‖) (𝓝[>] 0) atTop := by
  have hres : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
    riemannZeta_residue_one
  have hmap : Tendsto (fun h : ℝ => ((1 + d * h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ => ((1 + d * h : ℝ) : ℂ)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congr_arg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      rcases hd with rfl | rfl <;> linarith [Set.mem_Ioi.mp hh]
  have hprod : Tendsto (fun h : ℝ => (((1 + d * h : ℝ) : ℂ) - 1) * riemannZeta ((1 + d * h : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 1) := hres.comp hmap
  have hnorm_prod : Tendsto (fun h : ℝ => h * ‖riemannZeta ((1 + d * h : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 1) := by
    have := hprod.norm
    simp only [norm_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    rw [norm_mul]
    congr 1
    rw [show (((1 + d * h : ℝ) : ℂ) - 1) = ((d * h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh']
    rcases hd with rfl | rfl <;> simp
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ h * ‖riemannZeta ((1 + d * h : ℝ) : ℂ)‖ :=
    hnorm_prod.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine tendsto_atTop_mono' (𝓝[>] 0) (f₁ := fun h : ℝ => (1 / 2 : ℝ) / h) ?_ ?_
  · filter_upwards [hev, self_mem_nhdsWithin] with h hge hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    rw [div_le_iff₀ hh']
    linarith
  · simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (tendsto_inv_nhdsGT_zero : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop)

private lemma tendsto_norm_log_add (b : ℂ) :
    Tendsto (fun h : ℝ => ‖(Real.log h : ℂ) + b‖) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun h : ℝ => -Real.log h) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hsub : Tendsto (fun h : ℝ => -Real.log h - ‖b‖) (𝓝[>] 0) atTop :=
    hlog.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hsub
  filter_upwards [self_mem_nhdsWithin] with h _
  have htri : ‖(Real.log h : ℂ)‖ - ‖b‖ ≤ ‖(Real.log h : ℂ) + b‖ := by
    have := norm_sub_le ((Real.log h : ℂ) + b) b
    simp only [add_sub_cancel_right] at this
    linarith
  have habs : -Real.log h ≤ ‖(Real.log h : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact neg_le_abs _
  linarith

private lemma zetaSide_principal (n d : ℝ) (hd : d = 1 ∨ d = -1) :
    ZetaSide n d (principalZetaSide n) := by
  refine ⟨if d = 1 then 0 else Real.pi * Complex.I, ?_, ?_⟩
  · rcases hd with rfl | rfl
    · simp
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.exp_pi_mul_I, Complex.ofReal_neg,
        Complex.ofReal_one]
  · have hnorm_z := tendsto_norm_zeta_one_add_mul d hd
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < ‖riemannZeta ((1 + d * h : ℝ) : ℂ)‖ :=
      hnorm_z.eventually_gt_atTop 0
    have hlog_neg : ∀ᶠ h : ℝ in 𝓝[>] 0, Real.log h < 0 :=
      Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot 0
    filter_upwards [self_mem_nhdsWithin, hpos, hlog_neg] with h hh hzp hln
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    have hlog_eq : Complex.log (((1 + d * h : ℝ) : ℂ) - 1) =
        (Real.log h : ℂ) + (if d = 1 then 0 else Real.pi * Complex.I) := by
      rw [show (((1 + d * h : ℝ) : ℂ) - 1) = ((d * h : ℝ) : ℂ) by push_cast; ring]
      rcases hd with rfl | rfl
      · simp [Complex.ofReal_log hh'.le]
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul]
        rw [Complex.log, show ‖((-h : ℝ) : ℂ)‖ = h by simp [abs_of_pos hh'],
          Complex.arg_ofReal_of_neg (by linarith : -h < 0)]
    have harg_ne : ((Real.log h : ℂ) + (if d = 1 then 0 else Real.pi * Complex.I)) *
        riemannZeta ((1 + d * h : ℝ) : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        have hre := congr_arg Complex.re h0
        rcases hd with rfl | rfl
        · simp only [↓reduceIte, add_zero, Complex.ofReal_re, Complex.zero_re] at hre
          linarith
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
            sub_zero, add_zero, Complex.zero_re] at hre
          linarith
      · exact norm_pos_iff.mp hzp
    refine ⟨Complex.log (Complex.log (((1 + d * h : ℝ) : ℂ) - 1) * riemannZeta ((1 + d * h : ℝ) : ℂ)), ?_, ?_⟩
    · rw [Complex.exp_log (by rwa [hlog_eq]), hlog_eq]
    · simp [principalZetaSide]

private lemma re_tendsto_atTop_of_zetaSide {n d : ℝ} (hd : d = 1 ∨ d = -1)
    {f : ℝ → ℂ} (hf : ZetaSide n d f) :
    Tendsto (fun h => (f (1 + d * h)).re) (𝓝[>] 0) atTop := by
  rcases hf with ⟨b, _, hev⟩
  have hnorm_z := tendsto_norm_zeta_one_add_mul d hd
  have hnorm_l := tendsto_norm_log_add b
  have hprod : Tendsto (fun h : ℝ => ‖((Real.log h : ℂ) + b) * riemannZeta ((1 + d * h : ℝ) : ℂ)‖)
      (𝓝[>] 0) atTop := by
    simp_rw [norm_mul]
    exact hnorm_l.atTop_mul_atTop₀ hnorm_z
  have hlog : Tendsto (fun h : ℝ => Real.log ‖((Real.log h : ℂ) + b) * riemannZeta ((1 + d * h : ℝ) : ℂ)‖)
      (𝓝[>] 0) atTop := Real.tendsto_log_atTop.comp hprod
  have hfac : Tendsto (fun h : ℝ => (1 + d * h) ^ (n - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun h : ℝ => (1 + d * h) ^ (n - 1)) 0 := by
      have h1 : ContinuousAt (fun h : ℝ => 1 + d * h) 0 := by fun_prop
      exact h1.rpow_const (Or.inl (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun h : ℝ => (1 + d * h) ^ (n - 1) *
      Real.log ‖((Real.log h : ℂ) + b) * riemannZeta ((1 + d * h : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
    hfac.pos_mul_atTop (by norm_num) hlog
  refine hmul.congr' ?_
  filter_upwards [hev] with h ⟨w, hwe, hfe⟩
  rw [hfe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hnw : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  rw [hwe] at hnw
  rw [hnw, Real.log_exp]

private lemma not_ordinary_of_re_atTop {n d : ℝ} (hd : d = 1 ∨ d = -1)
    {f : ℝ → ℂ} (hre : Tendsto (fun h => (f (1 + d * h)).re) (𝓝[>] 0) atTop)
    {k : ℕ} {z : ℂ} (ho : Ordinary k f z) : False := by
  have hcont : ContinuousAt f 1 := by
    cases k with
    | zero =>
      have := ho.2
      rw [iteratedDeriv_zero] at this
      exact this.continuousAt
    | succ m =>
      have hd0 : ∀ᶠ s in 𝓝 (1 : ℝ), DifferentiableAt ℝ (iteratedDeriv 0 f) s :=
        ho.1 0 (Nat.succ_pos m)
      have h0 : DifferentiableAt ℝ f 1 := by
        simpa [iteratedDeriv_zero] using hd0.self_of_nhds
      exact h0.continuousAt
  have hmap : Tendsto (fun h : ℝ => 1 + d * h) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun h : ℝ => 1 + d * h) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h : ℝ => (f (1 + d * h)).re) (𝓝[>] 0) (𝓝 (f 1).re) :=
    (Complex.continuous_re.continuousAt.comp hcont).tendsto.comp hmap
  exact not_tendsto_nhds_of_tendsto_atTop hre _ hlim

private lemma difference_eq_sum (u : ℕ → ℝ) (m k : ℕ) :
    difference u m k = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * u (k + j) := by
  induction m generalizing k with
  | zero => simp [difference]
  | succ m ih =>
    simp only [difference, ih k, ih (k + 1)]
    have hsplit : ∀ (f : ℕ → ℝ),
        ∑ j ∈ Finset.range (m + 2), f j = f 0 + ∑ j ∈ Finset.range m, f (j + 1) + f (m + 1) := by
      intro f
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    rw [hsplit]
    rw [Finset.sum_range_succ' _ m]
    rw [Finset.sum_range_succ _ m]
    have hmid :
        (∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * u (k + (j + 1))) -
        (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (m.choose j : ℝ) * u (k + 1 + j)) =
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) * u (k + (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, show k + 1 + j = k + (j + 1) by omega, pow_succ]
      push_cast
      ring
    have hend : (-1 : ℝ) ^ (m + 1) * ((m + 1).choose (m + 1) : ℝ) * u (k + (m + 1)) =
        -((-1 : ℝ) ^ m * (m.choose m : ℝ) * u (k + 1 + m)) := by
      rw [Nat.choose_self, Nat.choose_self, show k + 1 + m = k + (m + 1) by omega, pow_succ]
      ring
    have h0 : (-1 : ℝ) ^ 0 * ((m + 1).choose 0 : ℝ) * u (k + 0) =
        (-1 : ℝ) ^ 0 * (m.choose 0 : ℝ) * u (k + 0) := by simp
    linarith

private lemma sum_alt_choose_pos {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) = -1 := by
  have h0 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) = 0 := by
    have := add_pow (-1 : ℝ) 1 m
    simp only [neg_add_cancel, zero_pow hm.ne', one_pow, mul_one] at this
    exact this.symm
  rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  linarith

private lemma log_zeta_asymptotic {n d : ℝ} (hd : d = 1 ∨ d = -1)
    {f : ℝ → ℂ} (hf : ZetaSide n d f) (j : ℕ) (hj : 1 ≤ j) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      |(f (1 + d * ((j : ℝ) * h))).re - (-Real.log h + Real.log (-Real.log h))| ≤
        Real.log (j : ℝ) + 4 := by
  rcases hf with ⟨b, _, hev⟩
  have hscale : Tendsto (fun h : ℝ => (j : ℝ) * h) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Continuous (fun h : ℝ => (j : ℝ) * h) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hh)
  have hev_j : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ w : ℂ,
      Complex.exp w = ((Real.log ((j : ℝ) * h) : ℂ) + b) * riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ) ∧
      f (1 + d * ((j : ℝ) * h)) = ((1 + d * ((j : ℝ) * h)) ^ (n - 1) : ℝ) * w := hscale.eventually hev
  have hnorm_prod : Tendsto (fun h : ℝ => ((j : ℝ) * h) * ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 1) := by
    have hmap : Tendsto (fun h : ℝ => ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun h : ℝ => ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have hre := congr_arg Complex.re heq
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        have hjh : 0 < (j : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hh)
        rcases hd with rfl | rfl <;> linarith
    have hp := (riemannZeta_residue_one.comp hmap).norm
    simp only [norm_one] at hp
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hjh : 0 < (j : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hh)
    dsimp only [Function.comp_apply]
    rw [norm_mul]
    congr 1
    rw [show (((1 + d * ((j : ℝ) * h) : ℝ) : ℂ) - 1) = ((d * ((j : ℝ) * h) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hjh]
    rcases hd with rfl | rfl <;> simp
  have hz_b : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (1 / 2 : ℝ) ≤ ((j : ℝ) * h) * ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ ∧
      ((j : ℝ) * h) * ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ ≤ 2 :=
    (hnorm_prod.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hnorm_prod.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hlog_neg : ∀ᶠ h : ℝ in 𝓝[>] 0, Real.log h ≤ -(2 * (Real.log (j : ℝ) + ‖b‖ + 2)) :=
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot _
  have hfac_err : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |(1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1| * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2) ≤ 1 := by
    have hderiv : HasDerivAt (fun x : ℝ => (1 + d * x) ^ (n - 1)) ((n - 1) * d) 0 := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + d * x) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add 1
      have := hlin.rpow_const (p := n - 1) (Or.inl (by norm_num))
      simpa [mul_comm] using this
    have hslope : Tendsto (fun x : ℝ => ((1 + d * x) ^ (n - 1) - 1) / x) (𝓝[>] 0) (𝓝 ((n - 1) * d)) := by
      have := hderiv.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using this
    have hbd : ∀ᶠ x : ℝ in 𝓝[>] 0, |((1 + d * x) ^ (n - 1) - 1) / x| ≤ |(n - 1) * d| + 1 :=
      (hslope.norm.eventually (ge_mem_nhds (show ‖(n - 1) * d‖ < |(n - 1) * d| + 1 by
        rw [Real.norm_eq_abs]; linarith))).mono fun x hx => by
          simpa only [Real.norm_eq_abs] using hx
    have hx_small : Tendsto (fun h : ℝ => h * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => h * (-Real.log h)) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun h : ℝ => h * Real.log h) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [mul_neg] using ht.neg
      have h2 : Tendsto (fun h : ℝ => h * Real.log (-Real.log h)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1), self_mem_nhdsWithin] with h hln hh
        have hh' : 0 < h := Set.mem_Ioi.mp hh
        have hpos : 1 ≤ -Real.log h := by linarith
        have hll_nn : 0 ≤ Real.log (-Real.log h) := Real.log_nonneg hpos
        have hll_le : Real.log (-Real.log h) ≤ -Real.log h := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < -Real.log h by linarith)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh'.le hll_nn)]
        exact mul_le_mul_of_nonneg_left hll_le hh'.le
      have h3 : Tendsto (fun h : ℝ => h * (Real.log (j : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous (fun h : ℝ => h * (Real.log (j : ℝ) + 2)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun h : ℝ => h * (-Real.log h) + h * Real.log (-Real.log h) + h * (Real.log (j : ℝ) + 2))
          (𝓝[>] 0) (𝓝 0) := by simpa using (h1.add h2).add h3
      refine hsum.congr' ?_
      filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with h hln
      have hpos : 1 ≤ -Real.log h := by linarith
      have hnn : 0 ≤ -Real.log h + Real.log (-Real.log h) := by
        linarith [Real.log_nonneg hpos]
      rw [abs_of_nonneg hnn]
      ring
    have hprod0 : Tendsto (fun h : ℝ => (j : ℝ) * (|(n - 1) * d| + 1) *
        (h * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hx_small.const_mul ((j : ℝ) * (|(n - 1) * d| + 1))
    filter_upwards [hscale.eventually hbd, hprod0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with h hb1 hp1 hh
    have hjh : 0 < (j : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hh)
    have hdiff : |(1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1| ≤ (|(n - 1) * d| + 1) * ((j : ℝ) * h) := by
      rw [abs_div, abs_of_pos hjh, div_le_iff₀ hjh] at hb1
      exact hb1
    calc |(1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1| * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2)
        ≤ ((|(n - 1) * d| + 1) * ((j : ℝ) * h)) * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (j : ℝ) * (|(n - 1) * d| + 1) * (h * (|-Real.log h + Real.log (-Real.log h)| + Real.log (j : ℝ) + 2)) := by ring
      _ ≤ 1 := hp1
  filter_upwards [hev_j, hz_b, hlog_neg, hfac_err, self_mem_nhdsWithin] with h ⟨w, hwe, hfe⟩ ⟨hzl, hzu⟩ hln hfe' hh
  have hh' : 0 < h := Set.mem_Ioi.mp hh
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjh : 0 < (j : ℝ) * h := mul_pos hjpos hh'
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast hj)
  have hml : 2 * (Real.log (j : ℝ) + ‖b‖ + 2) ≤ -Real.log h := by linarith
  have hml_pos : 0 < -Real.log h := by linarith [norm_nonneg b]
  have hlb_lo : (1 / 2 : ℝ) * (-Real.log h) ≤ ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ := by
    have hlog_mul : Real.log ((j : ℝ) * h) = Real.log (j : ℝ) + Real.log h := Real.log_mul hjpos.ne' hh'.ne'
    have htri := norm_sub_le ((Real.log ((j : ℝ) * h) : ℂ) + b) b
    simp only [add_sub_cancel_right] at htri
    have hnorm_l : -Real.log h - Real.log (j : ℝ) ≤ ‖(Real.log ((j : ℝ) * h) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, hlog_mul]
      linarith [neg_le_abs (Real.log (j : ℝ) + Real.log h)]
    linarith
  have hlb_hi : ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ ≤ 2 * (-Real.log h) := by
    have hlog_mul : Real.log ((j : ℝ) * h) = Real.log (j : ℝ) + Real.log h := Real.log_mul hjpos.ne' hh'.ne'
    calc ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖
        ≤ ‖(Real.log ((j : ℝ) * h) : ℂ)‖ + ‖b‖ := norm_add_le _ _
      _ = |Real.log (j : ℝ) + Real.log h| + ‖b‖ := by rw [Complex.norm_real, Real.norm_eq_abs, hlog_mul]
      _ ≤ Real.log (j : ℝ) + (-Real.log h) + ‖b‖ := by
          have := abs_add_le (Real.log (j : ℝ)) (Real.log h)
          have h1 : |Real.log (j : ℝ)| = Real.log (j : ℝ) := abs_of_nonneg hlogj_nn
          have h2 : |Real.log h| = -Real.log h := abs_of_neg (by linarith)
          linarith
      _ ≤ 2 * (-Real.log h) := by linarith
  have hw_re : w.re = Real.log ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ + Real.log ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ := by
    have hnw : Real.exp w.re = ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ * ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ := by
      rw [← Complex.norm_exp, hwe, norm_mul]
    have h1p : 0 < ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ := by linarith
    have h2p : 0 < ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ := by
      by_contra h0; push Not at h0
      have : ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this, mul_zero] at hzl; linarith
    rw [← Real.log_exp w.re, hnw, Real.log_mul h1p.ne' h2p.ne']
  have hl1 : |Real.log ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ - Real.log (-Real.log h)| ≤ Real.log 2 := by
    have h1p : 0 < ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ := by linarith
    rw [abs_le]; constructor
    · have := Real.log_le_log (by positivity) hlb_lo
      rw [Real.log_mul (by norm_num) hml_pos.ne', one_div, Real.log_inv] at this
      linarith
    · have := Real.log_le_log h1p hlb_hi
      rw [Real.log_mul (by norm_num) hml_pos.ne'] at this
      linarith
  have hl2 : |Real.log ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ - (-Real.log h)| ≤ Real.log (j : ℝ) + Real.log 2 := by
    have h2p : 0 < ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ := by
      by_contra h0; push Not at h0
      have : ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this, mul_zero] at hzl; linarith
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) hzl
      rw [Real.log_mul hjh.ne' h2p.ne', Real.log_mul hjpos.ne' hh'.ne', one_div, Real.log_inv] at this
      linarith
    · have := Real.log_le_log (mul_pos hjh h2p) hzu
      rw [Real.log_mul hjh.ne' h2p.ne', Real.log_mul hjpos.ne' hh'.ne'] at this
      linarith
  set L : ℝ := -Real.log h + Real.log (-Real.log h)
  have hw_err : |w.re - L| ≤ Real.log (j : ℝ) + 2 := by
    rw [hw_re]
    have := abs_add_le (Real.log ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ - Real.log (-Real.log h))
      (Real.log ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ - (-Real.log h))
    have heq : (Real.log ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ - Real.log (-Real.log h)) +
        (Real.log ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ - (-Real.log h)) =
        Real.log ‖(Real.log ((j : ℝ) * h) : ℂ) + b‖ +
        Real.log ‖riemannZeta ((1 + d * ((j : ℝ) * h) : ℝ) : ℂ)‖ - L := by dsimp [L]; ring
    rw [heq] at this
    linarith
  rw [hfe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hw_abs : |w.re| ≤ |L| + Real.log (j : ℝ) + 2 := by
    have := abs_add_le (w.re - L) L
    rw [sub_add_cancel] at this
    linarith
  have hmain_err : |(1 + d * ((j : ℝ) * h)) ^ (n - 1) * w.re - w.re| ≤ 1 := by
    rw [show (1 + d * ((j : ℝ) * h)) ^ (n - 1) * w.re - w.re = ((1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1) * w.re by ring, abs_mul]
    calc |(1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1| * |w.re|
        ≤ |(1 + d * ((j : ℝ) * h)) ^ (n - 1) - 1| * (|L| + Real.log (j : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hw_abs (abs_nonneg _)
      _ ≤ 1 := hfe'
  have := abs_add_le ((1 + d * ((j : ℝ) * h)) ^ (n - 1) * w.re - w.re) (w.re - L)
  rw [sub_add_sub_cancel] at this
  linarith

private lemma not_marchaud_of_zetaSide {n d : ℝ} (hn : 0 < n) (hd : d = 1 ∨ d = -1)
    {f : ℝ → ℂ} (hf : ZetaSide n d f) {m : ℕ} (hm : n < (m : ℝ))
    {z : ℂ} (hM : MarchaudIntegral n d m f z) : False := by
  have hm_pos : 0 < m := by exact_mod_cast (lt_trans hn hm)
  let g : ℝ → ℝ := fun s => (f s).re
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ j ∈ Finset.range m,
        |g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - (-Real.log h + Real.log (-Real.log h))| ≤
          Real.log ((j + 1 : ℕ) : ℝ) + 4 := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact log_zeta_asymptotic hd hf (j + 1) (Nat.succ_pos j)
  let Ctot : ℝ := |g 1| + ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) + 4)
  have hL_top : Tendsto (fun h : ℝ => -Real.log h + Real.log (-Real.log h)) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun h : ℝ => -Real.log h) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with h hln
    linarith [Real.log_nonneg (show 1 ≤ -Real.log h by linarith)]
  have hker_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, kernel n d m g h ≤ -(h ^ (-(1 + n))) := by
    filter_upwards [hall, hL_top.eventually_ge_atTop (Ctot + 1), self_mem_nhdsWithin] with h hj hL hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    have hdiff : difference (fun k => g (1 + d * ((k : ℝ) * h))) m 0 ≤ -1 := by
      rw [difference_eq_sum, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      set L : ℝ := -Real.log h + Real.log (-Real.log h)
      have hrest : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) =
          -L + ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * (g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - L) := by
        have h1 : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * L = -L := by
          rw [← Finset.sum_mul, sum_alt_choose_pos hm_pos, neg_one_mul]
        rw [← h1, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hrest]
      have hsum_le : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
            (g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - L) ≤
          ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) + 4) := by
        apply Finset.sum_le_sum
        intro j hj_mem
        calc (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * (g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - L)
            ≤ |(-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * (g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - L)| := le_abs_self _
          _ = (m.choose (j + 1) : ℝ) * |g (1 + d * (((j + 1 : ℕ) : ℝ) * h)) - L| := by
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ (m.choose (j + 1) : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) + 4) :=
              mul_le_mul_of_nonneg_left (hj j hj_mem) (Nat.cast_nonneg _)
      have hg1 : g 1 ≤ |g 1| := le_abs_self _
      linarith
    unfold kernel
    rw [Real.rpow_neg hh'.le]
    calc difference (fun k => g (1 + d * ((k : ℝ) * h))) m 0 / h ^ (1 + n)
        ≤ (-1) / h ^ (1 + n) := div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg hh'.le _)
      _ = -(h ^ (1 + n))⁻¹ := by ring
  rcases hM.1 with ⟨hint, p, _, hp_lim, _, _⟩
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hker_ev
  rcases hker_ev with ⟨δ0, hδ0_pos, hδ0⟩
  let δ : ℝ := min (δ0 / 2) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hker_on : ∀ h : ℝ, 0 < h → h ≤ δ → kernel n d m g h ≤ -(h ^ (-(1 + n))) := by
    intro h hh hle
    exact hδ0 ⟨hh, lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hbot : Tendsto (fun a : ℝ => ∫ h in a..(1 : ℝ), kernel n d m g h) (𝓝[>] 0) atBot := by
    have hpow_lim : Tendsto (fun a : ℝ => (δ ^ (-n) - a ^ (-n)) / n + ∫ h in δ..(1 : ℝ), kernel n d m g h)
        (𝓝[>] 0) atBot := by
      have ha_top : Tendsto (fun a : ℝ => a ^ (-n)) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun a : ℝ => a ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hcont : ContinuousAt (fun a : ℝ => a ^ n) 0 := continuousAt_id.rpow_const (Or.inr hn.le)
            have : (0 : ℝ) ^ n = 0 := Real.zero_rpow hn.ne'
            simpa [this] using hcont.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with a ha
            exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp ha) n
        have h2 := tendsto_inv_nhdsGT_zero.comp h1
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha
        simp [Real.rpow_neg (Set.mem_Ioi.mp ha).le]
      have hneg : Tendsto (fun a : ℝ => (δ ^ (-n) - a ^ (-n)) / n) (𝓝[>] 0) atBot := by
        have h1 := tendsto_neg_atTop_atBot.comp ha_top
        have h2 := (tendsto_const_nhds (x := δ ^ (-n))).add_atBot h1
        simpa [sub_eq_add_neg, div_eq_mul_inv] using h2.atBot_mul_const (inv_pos.mpr hn)
      exact hneg.atBot_add tendsto_const_nhds
    refine tendsto_atBot_mono' _ ?_ hpow_lim
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with a ⟨ha_pos, ha_lt⟩
    have hsplit : ∫ h in a..(1 : ℝ), kernel n d m g h =
        (∫ h in a..δ, kernel n d m g h) + ∫ h in δ..(1 : ℝ), kernel n d m g h :=
      (intervalIntegral.integral_add_adjacent_intervals (hint a δ ha_pos hδ_pos) (hint δ 1 hδ_pos (by norm_num))).symm
    rw [hsplit]
    have hhint : ∀ a δ, 0 < a → a < δ → (∀ h, 0 < h → h ≤ δ → kernel n d m g h ≤ -(h ^ (-(1 + n)))) →
        ∫ h in a..δ, kernel n d m g h ≤ (δ ^ (-n) - a ^ (-n)) / n := by
      intro a' δ' ha' hlt' hker'
      have hint_neg : IntervalIntegrable (fun h : ℝ => -(h ^ (-(1 + n)))) volume a' δ' := by
        have : ContinuousOn (fun h : ℝ => -(h ^ (-(1 + n)))) (Set.uIcc a' δ') := by
          rw [Set.uIcc_of_le hlt'.le]
          intro h hh
          exact ((continuousAt_id.rpow_const (Or.inl (show h ≠ 0 by linarith [hh.1]))).neg).continuousWithinAt
        exact this.intervalIntegrable
      have hmono : ∫ h in a'..δ', kernel n d m g h ≤ ∫ h in a'..δ', -(h ^ (-(1 + n))) :=
        intervalIntegral.integral_mono_on hlt'.le (hint a' δ' ha' (lt_trans ha' hlt')) hint_neg
          fun h hh => hker' h (by linarith [hh.1]) hh.2
      have hval : ∫ h in a'..δ', -(h ^ (-(1 + n))) = (δ' ^ (-n) - a' ^ (-n)) / n := by
        have hderiv : ∀ h ∈ Set.uIcc a' δ', HasDerivAt (fun x : ℝ => x ^ (-n) / n) (-(h ^ (-(1 + n)))) h := by
          intro h hh
          rw [Set.uIcc_of_le hlt'.le] at hh
          have hpos : 0 < h := by linarith [hh.1]
          have hd1 := Real.hasDerivAt_rpow_const (x := h) (p := -n) (Or.inl hpos.ne')
          have hd2 := hd1.div_const n
          have hexp : (-n - 1 : ℝ) = -(1 + n) := by ring
          have : -n * h ^ (-n - 1) / n = -(h ^ (-(1 + n))) := by
            rw [hexp]
            field_simp [hn.ne']
          rwa [this] at hd2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_neg]
        ring
      linarith
    linarith [hhint a δ ha_pos ha_lt hker_on]
  exact not_tendsto_nhds_of_tendsto_atBot hbot p hp_lim

private theorem sol_main :
    ∀ n : ℝ, 0 < n → ∀ d : ℝ, (d = 1 ∨ d = -1) →
    ZetaSide n d (principalZetaSide n) ∧
    ∀ f : ℝ → ℂ, ZetaSide n d f →
      Tendsto (fun h => (f (1 + d * h)).re) (𝓝[>] 0) atTop ∧
      (∀ k : ℕ, n = (k : ℝ) + 1 →
        ¬ ∃ z : ℂ, Ordinary k (gammaSide n) z ∧ Ordinary k f (-z)) ∧
      (∀ m : ℕ, n < (m : ℝ) →
        ¬ ∃ z : ℂ, MarchaudIntegral n d m (gammaSide n) z ∧ MarchaudIntegral n d m f (-z)) := by
  intro n hn d hd
  refine ⟨zetaSide_principal n d hd, fun f hf => ?_⟩
  have hre := re_tendsto_atTop_of_zetaSide hd hf
  refine ⟨hre, ?_, ?_⟩
  · intro k _ ⟨z, _, hof⟩
    exact not_ordinary_of_re_atTop (n := n) hd hre hof
  · intro m hm ⟨z, _, hmf⟩
    exact not_marchaud_of_zetaSide hn hd hf hm hmf

end OMA.S_mo_251013_c2

theorem OMA.solution : type_of% @OMA.S_mo_251013_c2.main :=
  OMA.S_mo_251013_c2.sol_main
