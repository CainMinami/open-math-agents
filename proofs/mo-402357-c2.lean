import OMAStatements.S_mo_402357_c2
import Mathlib

namespace OMA.S_mo_402357_c2

open Filter Topology
open scoped ArithmeticFunction.sigma BigOperators

private noncomputable def sigmaC (d : ℕ) : ℕ := ArithmeticFunction.sigma 1 d

private lemma norm_nat_cpow_eq {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ‖(d : ℂ) ^ z‖ = (d : ℝ) ^ z.re := by
  exact Complex.norm_natCast_cpow_of_pos hd z

private lemma summable_sigma_div_pow {r : ℝ} (hr : 2 < r) :
    Summable (fun d : ℕ => ((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ r) := by
  have h1 : Summable (fun d : ℕ => (sigmaC d : ℝ) / (d : ℝ) ^ r) := by
    let f : ℕ → ℂ := fun a => if a = 0 then 0 else (1 : ℂ)
    let g : ℕ → ℂ := fun b => if b = 0 then 0 else (b : ℂ)
    have hf : LSeriesSummable f (r : ℂ) := by
      rw [LSeriesSummable]
      apply Summable.of_norm_bounded (g := fun a : ℕ => (a : ℝ) ^ (-r)) (Real.summable_nat_rpow.mpr (by linarith))
      intro a
      by_cases ha : a = 0
      · subst ha; simp only [LSeries.term, ↓reduceIte, norm_zero]; positivity
      · simp only [LSeries.term, f, ha, ↓reduceIte, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero ha), Complex.ofReal_re]
        rw [Real.rpow_neg (by positivity), one_div]
    have hg : LSeriesSummable g (r : ℂ) := by
      rw [LSeriesSummable]
      apply Summable.of_norm_bounded (g := fun b : ℕ => (b : ℝ) ^ (1 - r)) (Real.summable_nat_rpow.mpr (by linarith))
      intro b
      by_cases hb : b = 0
      · subst hb; simp only [LSeries.term, ↓reduceIte, norm_zero]; positivity
      · simp only [LSeries.term, g, hb, ↓reduceIte, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hb), Complex.ofReal_re]
        rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity),
          show (b : ℝ) * (b : ℝ) ^ (-r) = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (-r) by rw [Real.rpow_one],
          ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
        ring_nf
        exact le_rfl
    have hconv := LSeriesSummable.convolution hf hg
    refine hconv.norm.congr fun d => ?_
    by_cases hd : d = 0
    · subst hd; simp [LSeries.term, sigmaC, show r ≠ 0 by linarith]
    · simp only [LSeries.term, hd, ↓reduceIte, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd), Complex.ofReal_re]
      congr 1
      have : LSeries.convolution f g d = (sigmaC d : ℂ) := by
        unfold sigmaC
        rw [LSeries.convolution_def, ArithmeticFunction.sigma_one_apply]
        dsimp only
        rw [Nat.sum_divisorsAntidiagonal' (fun a b => f a * g b)]
        push_cast
        apply Finset.sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
        have hq0 : d / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk)).ne'
        simp [f, g, hk0, hq0]
      rw [this, Complex.norm_natCast]
  have h2 : Summable (fun d : ℕ => 2 * (d : ℝ) / (d : ℝ) ^ r) := by
    refine ((Real.summable_nat_rpow.mpr (show 1 - r < -1 by linarith)).mul_left 2).congr fun d => ?_
    by_cases hd : d = 0
    · subst hd; simp [show 1 - r ≠ 0 by linarith]
    · rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
        show (d : ℝ) * (d : ℝ) ^ (-r) = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-r) by rw [Real.rpow_one],
        ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))]
      ring_nf
  exact (h1.add h2).congr fun d => by ring

private lemma A_eq_tsum {z : ℂ} (hz : 2 < z.re) :
    A z = ∑' d : ℕ, (if d = 0 then (0 : ℂ) else ((sigmaC d : ℂ) - 2 * (d : ℂ)) / (d : ℂ) ^ z) := by
  unfold A
  have hf_sum : LSeriesSummable (fun n => if n = 0 then (0 : ℂ) else 1) z := by
    rw [LSeriesSummable]
    apply Summable.of_norm_bounded (g := fun a : ℕ => (a : ℝ) ^ (-z.re)) (Real.summable_nat_rpow.mpr (by linarith))
    intro a
    by_cases ha : a = 0
    · subst ha; simp only [LSeries.term, ↓reduceIte, norm_zero]; positivity
    · simp only [LSeries.term, ha, ↓reduceIte, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero ha)]
      rw [Real.rpow_neg (by positivity), one_div]
  have hg_sum : LSeriesSummable (fun n => if n = 0 then (0 : ℂ) else (n : ℂ)) z := by
    rw [LSeriesSummable]
    apply Summable.of_norm_bounded (g := fun b : ℕ => (b : ℝ) ^ (1 - z.re)) (Real.summable_nat_rpow.mpr (by linarith))
    intro b
    by_cases hb : b = 0
    · subst hb; simp only [LSeries.term, ↓reduceIte, norm_zero]; positivity
    · simp only [LSeries.term, hb, ↓reduceIte, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hb)]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity),
        show (b : ℝ) * (b : ℝ) ^ (-z.re) = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (-z.re) by rw [Real.rpow_one],
        ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
      ring_nf
      exact le_rfl
  have h1 : riemannZeta z = LSeries (fun n => if n = 0 then (0 : ℂ) else 1) z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
    rw [LSeries, hf_sum.tsum_eq_zero_add]
    simp only [LSeries.term, ↓reduceIte, zero_add]
    apply tsum_congr
    intro n
    simp [Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one]
  have h2 : riemannZeta (z - 1) = LSeries (fun n => if n = 0 then (0 : ℂ) else (n : ℂ)) z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
    rw [LSeries, hg_sum.tsum_eq_zero_add]
    simp only [LSeries.term, ↓reduceIte, zero_add]
    apply tsum_congr
    intro n
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, one_div_div]
  rw [h1, h2, ← LSeries_convolution' hf_sum hg_sum]
  have hconv_sum : Summable (fun d : ℕ => LSeries.term (LSeries.convolution (fun n => if n = 0 then (0 : ℂ) else 1) (fun n => if n = 0 then (0 : ℂ) else (n : ℂ))) z d) :=
    hf_sum.convolution hg_sum
  have hg_term_sum : Summable (fun d : ℕ => (2 : ℂ) * LSeries.term (fun n => if n = 0 then (0 : ℂ) else (n : ℂ)) z d) :=
    hg_sum.mul_left 2
  rw [LSeries, LSeries, ← tsum_mul_left, ← hconv_sum.tsum_sub hg_term_sum]
  apply tsum_congr
  intro d
  by_cases hd : d = 0
  · subst hd; simp [LSeries.term]
  · simp only [LSeries.term, hd, ↓reduceIte]
    have hcd : LSeries.convolution (fun n => if n = 0 then (0 : ℂ) else 1) (fun n => if n = 0 then (0 : ℂ) else (n : ℂ)) d = (sigmaC d : ℂ) := by
      unfold sigmaC
      rw [LSeries.convolution_def, ArithmeticFunction.sigma_one_apply]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal' (fun a b => (if a = 0 then (0 : ℂ) else 1) * (if b = 0 then (0 : ℂ) else (b : ℂ)))]
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
      have hq0 : d / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk)).ne'
      simp [hk0, hq0]
    rw [hcd]
    ring

private lemma tendsto_vertical_avg {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun T : ℝ => (∫ t in -T..T, Complex.exp ((t * r : ℝ) * Complex.I)) / (2 * T : ℂ))
      atTop (𝓝 0) := by
  have hnorm : ∀ T : ℝ, 0 < T →
      ‖(∫ t in -T..T, Complex.exp ((t * r : ℝ) * Complex.I)) / (2 * T : ℂ)‖ ≤ 1 / (T * |r|) := by
    intro T hT
    have hcr : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
    have hint : ∫ t in -T..T, Complex.exp ((t * r : ℝ) * Complex.I) =
        (Complex.exp ((T * r : ℝ) * Complex.I) - Complex.exp ((-T * r : ℝ) * Complex.I)) / ((r : ℂ) * Complex.I) := by
      have hderiv : ∀ t ∈ Set.uIcc (-T) T,
          HasDerivAt (fun x : ℝ => Complex.exp ((x * r : ℝ) * Complex.I) / ((r : ℂ) * Complex.I))
            (Complex.exp ((t * r : ℝ) * Complex.I)) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ => ((x * r : ℝ) : ℂ) * Complex.I) ((r : ℂ) * Complex.I) t := by
          have := ((hasDerivAt_id t).mul_const r).ofReal_comp.mul_const Complex.I
          simpa using this
        have := (Complex.hasDerivAt_exp _).comp t hlin
        have hdiv := this.div_const ((r : ℂ) * Complex.I)
        simpa [mul_div_cancel_right₀ _ hcr] using hdiv
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) (-T) T)]
      ring
    rw [hint, norm_div, norm_div]
    have htop : ‖Complex.exp ((T * r : ℝ) * Complex.I) - Complex.exp ((-T * r : ℝ) * Complex.I)‖ ≤ 2 := by
      calc ‖Complex.exp ((T * r : ℝ) * Complex.I) - Complex.exp ((-T * r : ℝ) * Complex.I)‖
          ≤ ‖Complex.exp ((T * r : ℝ) * Complex.I)‖ + ‖Complex.exp ((-T * r : ℝ) * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    have hden1 : ‖(r : ℂ) * Complex.I‖ = |r| := by simp [Complex.norm_real]
    have hden2 : ‖(2 * T : ℂ)‖ = 2 * T := by
      rw [show (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hden1, hden2]
    have hpos1 : 0 < |r| := abs_pos.mpr hr
    calc ‖Complex.exp ((T * r : ℝ) * Complex.I) - Complex.exp ((-T * r : ℝ) * Complex.I)‖ / |r| / (2 * T)
        ≤ 2 / |r| / (2 * T) := by gcongr
      _ = 1 / (T * |r|) := by field_simp
  have h1 : Tendsto (fun T : ℝ => (T * |r|)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const (abs_pos.mpr hr) tendsto_id)
  refine squeeze_zero_norm' ?_ (by simpa [one_div] using h1)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (hnorm T hT).trans_eq (by ring)

private lemma verticalMean_tendsto {s : ℂ} (hs : 2 < s.re) {n : ℕ} (hn : 0 < n) :
    Tendsto (verticalMean s n) atTop (𝓝 ((sigmaC n : ℂ) - 2 * (n : ℂ))) := by
  let coef : ℕ → ℂ := fun d => if d = 0 then 0 else (sigmaC d : ℂ) - 2 * (d : ℂ)
  let F : ℕ → ℝ → ℂ := fun d T =>
    if d = 0 then 0
    else (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s)) *
      ((∫ t in -T..T, Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I)) / (2 * T : ℂ))
  have hterm_eq : ∀ (d : ℕ) (t : ℝ), d ≠ 0 →
      (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I) =
      (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s)) * Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I) := by
    intro d t hd
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_add _ _ hd0]
    have hlogn : (n : ℂ) ^ (t * Complex.I) = Complex.exp ((t * Real.log n : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      congr 1; push_cast; ring
    have hlogd : (d : ℂ) ^ (t * Complex.I) = Complex.exp ((t * Real.log d : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hd0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      congr 1; push_cast; ring
    rw [hlogn, hlogd]
    have hsub : Complex.exp ((t * Real.log n : ℝ) * Complex.I) / Complex.exp ((t * Real.log d : ℝ) * Complex.I) =
        Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [← hsub]
    ring
  have hbound_sum : Summable (fun d : ℕ => (n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re)) :=
    (summable_sigma_div_pow hs).mul_left _
  have hvm_eq : ∀ T : ℝ, 0 < T → verticalMean s n T = ∑' d : ℕ, F d T := by
    intro T hT
    unfold verticalMean
    have hA : ∀ t : ℝ, A (s + t * Complex.I) * (n : ℂ) ^ (s + t * Complex.I) =
        ∑' d : ℕ, (if d = 0 then (0 : ℂ) else (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)) := by
      intro t
      have hre : 2 < (s + t * Complex.I).re := by simpa using hs
      rw [A_eq_tsum hre, ← tsum_mul_right]
      apply tsum_congr
      intro d
      by_cases hd : d = 0
      · subst hd; simp
      · simp [hd, coef]
    simp_rw [hA]
    have hswap : ∫ t in -T..T, ∑' d : ℕ,
        (if d = 0 then (0 : ℂ) else (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)) =
        ∑' d : ℕ, ∫ t in -T..T,
        (if d = 0 then (0 : ℂ) else (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      apply MeasureTheory.integral_tsum
      · intro d
        by_cases hd : d = 0
        · subst hd; simpa using (MeasureTheory.aestronglyMeasurable_const (b := (0 : ℂ)))
        · have heq : (fun t : ℝ => if d = 0 then (0 : ℂ) else (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)) =
              fun t : ℝ => (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s)) * Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I) :=
            funext fun t => by simp [hd, hterm_eq d t hd]
          rw [heq]
          exact Continuous.aestronglyMeasurable (by fun_prop)
      · have hle : ∀ d : ℕ, (∫⁻ t in Set.Ioc (-T) T, ‖if d = 0 then (0 : ℂ) else (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)‖ₑ) ≤
            ENNReal.ofReal ((2 * T) * ((n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re))) := by
          intro d
          by_cases hd : d = 0
          · subst hd; simp
          · simp only [hd, ↓reduceIte]
            calc ∫⁻ t in Set.Ioc (-T) T, ‖(coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)‖ₑ
                ≤ ∫⁻ _t in Set.Ioc (-T) T, ENNReal.ofReal ((n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re)) := by
                  apply MeasureTheory.lintegral_mono
                  intro t
                  dsimp only
                  have hteq : (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I) =
                      (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s)) * Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I) :=
                    hterm_eq d t hd
                  rw [hteq]
                  rw [← ofReal_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                    norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos hn,
                    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd)]
                  apply ENNReal.ofReal_le_ofReal
                  have hc : ‖coef d‖ ≤ (sigmaC d : ℝ) + 2 * (d : ℝ) := by
                    simp only [coef, hd, ↓reduceIte]
                    calc ‖(sigmaC d : ℂ) - 2 * (d : ℂ)‖
                        ≤ ‖(sigmaC d : ℂ)‖ + ‖2 * (d : ℂ)‖ := norm_sub_le _ _
                      _ = (sigmaC d : ℝ) + 2 * (d : ℝ) := by simp
                  calc ‖coef d‖ * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re)
                      ≤ ((sigmaC d : ℝ) + 2 * (d : ℝ)) * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re) :=
                        mul_le_mul_of_nonneg_right hc (by positivity)
                    _ = (n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re) := by ring
              _ = ENNReal.ofReal ((n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re)) * MeasureTheory.volume (Set.Ioc (-T) T) := by
                  rw [MeasureTheory.setLIntegral_const]
              _ = ENNReal.ofReal ((2 * T) * ((n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re))) := by
                  rw [Real.volume_Ioc, show T - -T = 2 * T by ring,
                    ← ENNReal.ofReal_mul (by positivity), mul_comm]
        have htsum_ne : (∑' d : ℕ, ENNReal.ofReal ((2 * T) * ((n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re)))) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) (hbound_sum.mul_left (2 * T))]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top htsum_ne (ENNReal.tsum_le_tsum hle)
    rw [hswap, ← tsum_div_const]
    apply tsum_congr
    intro d
    by_cases hd : d = 0
    · subst hd
      simp [F]
    · simp only [F, hd, ↓reduceIte]
      have : (fun t : ℝ => (coef d / (d : ℂ) ^ (s + t * Complex.I)) * (n : ℂ) ^ (s + t * Complex.I)) =
          fun t : ℝ => (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s)) * Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I) :=
        funext fun t => hterm_eq d t hd
      rw [this, intervalIntegral.integral_const_mul, mul_div_assoc]
  have hlim_single : ∀ d : ℕ, Tendsto (F d) atTop (𝓝 (if d = n then (sigmaC n : ℂ) - 2 * (n : ℂ) else 0)) := by
    intro d
    by_cases hd : d = 0
    · subst hd; simp [F, hn.ne]
    · by_cases hdn : d = n
      · subst hdn
        have : ∀ T : ℝ, 0 < T → F d T = (sigmaC d : ℂ) - 2 * (d : ℂ) := by
          intro T hT
          simp only [F, hd, ↓reduceIte, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, coef]
          have hds : (d : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hd))
          rw [div_self hds, mul_one, intervalIntegral.integral_const, Complex.real_smul, mul_one]
          have h2T : (2 * T : ℂ) ≠ 0 := by
            rw [show (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; rfl]
            exact Complex.ofReal_ne_zero.mpr (by linarith)
          have hsub : T - -T = 2 * T := by ring
          rw [hsub]
          have hcast : ((2 * T : ℝ) : ℂ) = (2 * T : ℂ) := by push_cast; rfl
          rw [hcast, div_self h2T, mul_one]
        simp only [↓reduceIte]
        exact tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (this T hT).symm)
      · simp only [F, hd, hdn, ↓reduceIte]
        have hr_ne : Real.log (n : ℝ) - Real.log (d : ℝ) ≠ 0 := by
          intro h0
          have hlog : Real.log (n : ℝ) = Real.log (d : ℝ) := sub_eq_zero.mp h0
          have heq : (n : ℝ) = (d : ℝ) :=
            Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hn))
              (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))) hlog
          exact hdn (by exact_mod_cast heq.symm)
        simpa using (tendsto_vertical_avg hr_ne).const_mul (coef d * ((n : ℂ) ^ s / (d : ℂ) ^ s))
  have htsum_lim : Tendsto (fun T : ℝ => ∑' d : ℕ, F d T) atTop (𝓝 (∑' d : ℕ, if d = n then (sigmaC n : ℂ) - 2 * (n : ℂ) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hbound_sum hlim_single
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT d
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, norm_zero]
      positivity
    · simp only [hd, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos hn,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd)]
      have hden : ‖(2 : ℂ) * (T : ℂ)‖ = 2 * T := by
        rw [show (2 : ℂ) * (T : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have havg_le : ‖∫ t in -T..T, Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I)‖ / (‖(2 : ℂ)‖ * ‖(T : ℂ)‖) ≤ 1 := by
        rw [← norm_mul, hden]
        have h1 : ‖∫ t in -T..T, Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I)‖ ≤ 1 * |T - -T| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t _
          rw [Complex.norm_exp_ofReal_mul_I]
        rw [show 1 * |T - -T| = 2 * T by rw [one_mul, abs_of_pos (by linarith)]; ring] at h1
        exact (div_le_one (by linarith)).mpr h1
      have hc : ‖coef d‖ ≤ (sigmaC d : ℝ) + 2 * (d : ℝ) := by
        simp only [coef, hd, ↓reduceIte]
        calc ‖(sigmaC d : ℂ) - 2 * (d : ℂ)‖
            ≤ ‖(sigmaC d : ℂ)‖ + ‖2 * (d : ℂ)‖ := norm_sub_le _ _
          _ = (sigmaC d : ℝ) + 2 * (d : ℝ) := by simp
      calc ‖coef d‖ * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re) *
            (‖∫ t in -T..T, Complex.exp ((t * (Real.log n - Real.log d) : ℝ) * Complex.I)‖ / (‖(2 : ℂ)‖ * ‖(T : ℂ)‖))
          ≤ ‖coef d‖ * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re) * 1 :=
            mul_le_mul_of_nonneg_left havg_le (by positivity)
        _ = ‖coef d‖ * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re) := mul_one _
        _ ≤ ((sigmaC d : ℝ) + 2 * (d : ℝ)) * ((n : ℝ) ^ s.re / (d : ℝ) ^ s.re) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (n : ℝ) ^ s.re * (((sigmaC d : ℝ) + 2 * (d : ℝ)) / (d : ℝ) ^ s.re) := by ring
  rw [tsum_ite_eq] at htsum_lim
  exact htsum_lim.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (hvm_eq T hT).symm)

private lemma perfect_iff_sigmaC_eq {n : ℕ} (hn : 0 < n) : Nat.Perfect n ↔ sigmaC n = 2 * n := by
  unfold sigmaC
  rw [ArithmeticFunction.sigma_one_apply, Nat.perfect_iff_sum_divisors_eq_two_mul hn]

private lemma sigmaC_prime_pow_lt {p k : ℕ} (hp : p.Prime) : sigmaC (p ^ k) + 1 ≤ 2 * p ^ k := by
  unfold sigmaC
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp]
  rw [Finset.sum_map, Function.Embedding.coeFn_mk]
  have hp2 : 2 ≤ p := hp.two_le
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (m + 1) = p * p ^ m := by ring
    have h2m : 2 * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hp2
    omega

private lemma dvd_sigmaC_of_mod_eq {q n : ℕ} (hq : q = 3 ∨ q = 4) (hmod : n ≡ q - 1 [MOD q]) :
    q ∣ sigmaC n := by
  unfold sigmaC
  rw [ArithmeticFunction.sigma_one_apply]
  have hn_pos : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    rcases hq with rfl | rfl <;> exact absurd hmod (by decide)
  by_cases h3 : q = 3
  · subst h3
    have hsum : 2 * ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, (d + n / d) := by
      rw [Finset.sum_add_distrib, show (∑ x ∈ n.divisors, n / x) = ∑ x ∈ n.divisors, x from Nat.sum_div_divisors n id]
      ring
    have hpair : ∀ d ∈ n.divisors, 3 ∣ d + n / d := by
      intro d hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hmod_mul : (d % 3) * ((n / d) % 3) % 3 = 2 := by
        rw [← Nat.mul_mod, hmul]; exact hmod
      have hlt1 : d % 3 < 3 := Nat.mod_lt _ (by omega)
      have hlt2 : (n / d) % 3 < 3 := Nat.mod_lt _ (by omega)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      interval_cases (d % 3) <;> interval_cases ((n / d) % 3) <;> omega
    have h2 : 3 ∣ 2 * ∑ d ∈ n.divisors, d := by
      rw [hsum]
      exact Finset.dvd_sum hpair
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) h2
  · have hq4 : q = 4 := by rcases hq with rfl | rfl <;> [exact absurd rfl h3; rfl]
    subst hq4
    have hnosq : ∀ d ∈ n.divisors, d ≠ n / d := by
      intro d hd heq
      have hsq : d * d = n := by
        have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        rwa [← heq] at hmul
      have hm : (d % 4) * (d % 4) % 4 = 3 := by
        rw [← Nat.mul_mod, hsq]; exact hmod
      have hlt : d % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases (d % 4) <;> omega
    have hlow : ∀ d ∈ n.divisors, 4 ∣ d + n / d := by
      intro d hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hm : (d % 4) * ((n / d) % 4) % 4 = 3 := by
        rw [← Nat.mul_mod, hmul]; exact hmod
      have h1 : d % 4 < 4 := Nat.mod_lt _ (by omega)
      have h2 : (n / d) % 4 < 4 := Nat.mod_lt _ (by omega)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      interval_cases (d % 4) <;> interval_cases ((n / d) % 4) <;> omega
    let low := n.divisors.filter (fun d => d < n / d)
    have hpart : ∑ d ∈ n.divisors, d = ∑ d ∈ low, (d + n / d) := by
      rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d < n / d)]
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_bij (fun d _ => n / d)
      · intro d hd
        rw [Finset.mem_filter] at hd ⊢
        rw [not_lt] at hd
        have hdd := Nat.dvd_of_mem_divisors hd.1
        refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdd, hn_pos.ne'⟩, ?_⟩
        rw [Nat.div_div_self hdd hn_pos.ne']
        exact lt_of_le_of_ne hd.2 (hnosq d hd.1).symm
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_filter] at hd₁ hd₂
        have := congr_arg (fun x => n / x) heq
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁.1) hn_pos.ne',
            Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂.1) hn_pos.ne'] at this
        exact this
      · intro b hb
        rw [Finset.mem_filter] at hb
        have hbd := Nat.dvd_of_mem_divisors hb.1
        refine ⟨n / b, ?_, Nat.div_div_self hbd hn_pos.ne'⟩
        rw [Finset.mem_filter, not_lt]
        refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hbd, hn_pos.ne'⟩, ?_⟩
        rw [Nat.div_div_self hbd hn_pos.ne']
        exact hb.2.le
      · intro d hd
        rw [Finset.mem_filter] at hd
        exact (Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hn_pos.ne').symm
    rw [hpart]
    exact Finset.dvd_sum fun d hd => hlow d (Finset.mem_filter.mp hd).1

private theorem sol_main :
    ∀ s : ℂ, 2 < s.re →
      (∀ n : ℕ, 0 < n →
        (Tendsto (verticalMean s n) atTop (𝓝 0) ↔ Nat.Perfect n)) ∧
      (∀ p k : ℕ, p.Prime →
        (∃ L : ℂ, Tendsto (verticalMean s (p ^ k)) atTop (𝓝 L) ∧ L.re ≤ -1) ∧
        ¬ Nat.Perfect (p ^ k)) ∧
      (∀ q n : ℕ, (q = 3 ∨ q = 4) → n ≡ q - 1 [MOD q] →
        (∃ a : ℕ, Tendsto (verticalMean s n) atTop (𝓝 ((q : ℂ) * a - 2 * n)) ∧
          (q : ℂ) * a - 2 * n ≠ 0) ∧ ¬ Nat.Perfect n) := by
  intro s hs
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hlim := verticalMean_tendsto hs hn
    rw [perfect_iff_sigmaC_eq hn]
    constructor
    · intro h0
      have heq : ((sigmaC n : ℂ) - 2 * (n : ℂ)) = 0 := tendsto_nhds_unique hlim h0
      have : (sigmaC n : ℂ) = ((2 * n : ℕ) : ℂ) := by
        push_cast; exact sub_eq_zero.mp heq
      exact_mod_cast this
    · intro heq
      have h0 : ((sigmaC n : ℂ) - 2 * (n : ℂ)) = 0 := by rw [heq]; push_cast; ring
      rwa [h0] at hlim
  · intro p k hp
    have hpk : 0 < p ^ k := pow_pos hp.pos k
    have hlim := verticalMean_tendsto hs hpk
    have hlt := sigmaC_prime_pow_lt (k := k) hp
    refine ⟨⟨(sigmaC (p ^ k) : ℂ) - 2 * ((p ^ k : ℕ) : ℂ), hlim, ?_⟩, ?_⟩
    · simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      have hcast : (sigmaC (p ^ k) : ℝ) + 1 ≤ 2 * ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast ⊢
      linarith
    · rw [perfect_iff_sigmaC_eq hpk]; omega
  · intro q n hq hmod
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      rcases hq with rfl | rfl <;> exact absurd hmod (by decide)
    have hlim := verticalMean_tendsto hs hn
    rcases dvd_sigmaC_of_mod_eq hq hmod with ⟨a, ha⟩
    have hne : q * a ≠ 2 * n := by
      intro heq
      have hnd : ¬ q ∣ 2 * n := by
        rcases hq with rfl | rfl
        · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hmod]; decide
        · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hmod]; decide
      exact hnd ⟨a, heq.symm⟩
    refine ⟨⟨a, ?_, ?_⟩, ?_⟩
    · have : (sigmaC n : ℂ) - 2 * (n : ℂ) = (q : ℂ) * (a : ℂ) - 2 * (n : ℂ) := by
        rw [ha]; push_cast; rfl
      rwa [this] at hlim
    · intro h0
      have : ((q * a : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) := by
        push_cast; exact sub_eq_zero.mp h0
      exact hne (by exact_mod_cast this)
    · rw [perfect_iff_sigmaC_eq hn, ha]; exact hne

end OMA.S_mo_402357_c2

theorem OMA.solution : type_of% @OMA.S_mo_402357_c2.main :=
  OMA.S_mo_402357_c2.sol_main
