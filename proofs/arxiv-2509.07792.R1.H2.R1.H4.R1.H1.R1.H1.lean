import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

open Complex Filter Asymptotics Topology MeasureTheory Finset

namespace StirlingH1
noncomputable section

lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane :=
  Or.inl hz

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h; rw [h, zero_re] at hz; exact lt_irrefl 0 hz

/-- Elementary bound `‖exp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖` for all `z : ℂ`. -/
lemma norm_exp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z)) (z * Complex.exp ((u : ℂ) * z)) u := by
    intro u _
    have h1 : HasDerivAt (fun w : ℂ => w * z) z (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).mul_const z
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w * z)) (Complex.exp ((u : ℂ) * z) * z) (u : ℂ) :=
      (Complex.hasDerivAt_exp ((u : ℂ) * z)).comp (u : ℂ) h1
    simpa [mul_comm] using h2.comp_ofReal
  have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have heq : ∫ u : ℝ in (0 : ℝ)..1, z * Complex.exp ((u : ℂ) * z) = Complex.exp z - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [← heq]
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖z * Complex.exp ((u : ℂ) * z)‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
    apply Real.exp_le_exp.mpr
    calc ((u : ℂ) * z).re ≤ ‖(u : ℂ) * z‖ := Complex.re_le_norm _
      _ = |u| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = u * ‖z‖ := by rw [abs_of_pos hu.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- First + second integration by parts on `[0, 1]` for `log (s + k + u)`. -/
lemma em_step {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 -
      ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ)) =
      ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 := by
  have hre : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (s + (k : ℂ) + (u : ℂ)).re := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    simp only [add_re, natCast_re, ofReal_re]
    linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
  have hne : ∀ u ∈ Set.uIcc (0 : ℝ) 1, s + (k : ℂ) + (u : ℂ) ≠ 0 :=
    fun u hu => ne_zero_of_re_pos (hre u hu)
  have hu1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) 1 u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℂ => x - (1 / 2 : ℂ)) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).sub_const (1 / 2 : ℂ)
    simpa using h1.comp_ofReal
  have hv1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (s + (k : ℂ) + (x : ℂ)))
        (s + (k : ℂ) + (u : ℂ))⁻¹ u := by
    intro u hu
    have h1 : HasDerivAt (fun z : ℂ => (s + (k : ℂ)) + z) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).const_add (s + (k : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.log (s + (k : ℂ) + z))
        ((s + (k : ℂ) + (u : ℂ))⁻¹ * 1) (u : ℂ) :=
      (Complex.hasDerivAt_log (slitPlane_of_re_pos (hre u hu))).comp (u : ℂ) h1
    simpa using h2.comp_ofReal
  have hc1_u : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 1 := intervalIntegrable_const
  have hc1_v : IntervalIntegrable (fun u : ℝ => (s + (k : ℂ) + (u : ℂ))⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.inv₀ (by fun_prop) hne
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1 hc1_u hc1_v
  have h1_eval :
      ((1 - 1 / 2 : ℝ) : ℂ) * Complex.log (s + (k : ℂ) + (1 : ℝ)) -
        ((0 - 1 / 2 : ℝ) : ℂ) * Complex.log (s + (k : ℂ) + (0 : ℝ)) =
      (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 := by
    push_cast; ring_nf
  have hu2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (((x ^ 2 - x) / 2 : ℝ) : ℂ)) ((u - 1 / 2 : ℝ) : ℂ) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => (z ^ 2 - z) / 2) ((2 * (u : ℂ) ^ 1 - 1) / 2) (u : ℂ) :=
      ((hasDerivAt_pow 2 (u : ℂ)).sub (hasDerivAt_id (u : ℂ))).div_const 2
    have h1' : HasDerivAt (fun z : ℂ => (z ^ 2 - z) / 2) ((u : ℂ) - 1 / 2) (u : ℂ) := by
      convert h1 using 1; ring
    simpa using h1'.comp_ofReal
  have hv2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (s + (k : ℂ) + (x : ℂ))⁻¹)
        (-((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹) u := by
    intro u hu
    have h1 : HasDerivAt (fun z : ℂ => (s + (k : ℂ)) + z) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).const_add (s + (k : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => (s + (k : ℂ) + z)⁻¹)
        (-((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹ * 1) (u : ℂ) :=
      (hasDerivAt_inv (hne u hu)).comp (u : ℂ) h1
    simpa using h2.comp_ofReal
  have hc2_u : IntervalIntegrable (fun u : ℝ => ((u - 1 / 2 : ℝ) : ℂ)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hc2_v : IntervalIntegrable (fun u : ℝ => -((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) (fun u hu => pow_ne_zero 2 (hne u hu)))
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 hc2_u hc2_v
  have h2_eval :
      ((((1 : ℝ) ^ 2 - 1) / 2 : ℝ) : ℂ) * (s + (k : ℂ) + (1 : ℝ))⁻¹ -
        ((((0 : ℝ) ^ 2 - 0) / 2 : ℝ) : ℂ) * (s + (k : ℂ) + (0 : ℝ))⁻¹ = 0 := by
    norm_num
  rw [h1_eval] at ibp1
  rw [h2_eval] at ibp2
  simp only [one_mul, mul_neg, intervalIntegral.integral_neg] at ibp1 ibp2
  have hrhs :
      (∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2) =
      ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) * ((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹ :=
    intervalIntegral.integral_congr fun u _ => div_eq_mul_inv _ _
  rw [hrhs]
  linear_combination -ibp1 + ibp2

/-- Antiderivative of `log (s + x)` on `[0, n]`. -/
lemma integral_log_add {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..(n : ℝ), Complex.log (s + (x : ℂ)) =
      (s + (n : ℂ)) * Complex.log (s + (n : ℂ)) - (n : ℂ) - s * Complex.log s := by
  have hre : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ), 0 < (s + (x : ℂ)).re := by
    intro x hx
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hx
    simp only [add_re, ofReal_re]; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
      HasDerivAt (fun y : ℝ => (s + (y : ℂ)) * Complex.log (s + (y : ℂ)) - (s + (y : ℂ)))
        (Complex.log (s + (x : ℂ))) x := by
    intro x hx
    have hne : s + (x : ℂ) ≠ 0 := ne_zero_of_re_pos (hre x hx)
    have ha : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).const_add s
    have hl : HasDerivAt (fun z : ℂ => Complex.log (s + z)) ((s + (x : ℂ))⁻¹ * 1) (x : ℂ) :=
      (Complex.hasDerivAt_log (slitPlane_of_re_pos (hre x hx))).comp (x : ℂ) ha
    have hm : HasDerivAt (fun z : ℂ => (s + z) * Complex.log (s + z) - (s + z))
        (1 * Complex.log (s + (x : ℂ)) + (s + (x : ℂ)) * ((s + (x : ℂ))⁻¹ * 1) - 1) (x : ℂ) :=
      (ha.mul hl).sub ha
    have hm' : HasDerivAt (fun z : ℂ => (s + z) * Complex.log (s + z) - (s + z))
        (Complex.log (s + (x : ℂ))) (x : ℂ) := by
      convert hm using 1
      rw [one_mul, mul_one, mul_inv_cancel₀ hne, add_sub_cancel_right]
    exact hm'.comp_ofReal
  have hint : IntervalIntegrable (fun x : ℝ => Complex.log (s + (x : ℂ))) volume 0 (n : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have ha : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).const_add s
    have hc : ContinuousAt (fun z : ℂ => Complex.log (s + z)) (x : ℂ) :=
      ((Complex.hasDerivAt_log (slitPlane_of_re_pos (hre x hx))).comp (x : ℂ) ha).continuousAt
    exact (hc.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ofReal_natCast, ofReal_zero, add_zero]
  ring

/-- Helper: sum of unit-interval integrals of `log (s + k + u)`. -/
lemma sum_integral_log_add {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..(n : ℝ), Complex.log (s + (x : ℂ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hshift :
        ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (m : ℂ) + (u : ℂ)) =
          ∫ x : ℝ in (m : ℝ)..((m + 1 : ℕ) : ℝ), Complex.log (s + (x : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun x : ℝ => Complex.log (s + (x : ℂ))) (m : ℝ) (a := (0 : ℝ)) (b := 1)
      simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hcomp
    rw [hshift]
    have hcont : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun x : ℝ => Complex.log (s + (x : ℂ))) volume a b := by
      intro a b ha hab
      apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hre : 0 < (s + (x : ℂ)).re := by simp only [add_re, ofReal_re]; linarith [hx.1]
      have ha' : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).const_add s
      have hc : ContinuousAt (fun z : ℂ => Complex.log (s + z)) (x : ℂ) :=
        ((Complex.hasDerivAt_log (slitPlane_of_re_pos hre)).comp (x : ℂ) ha').continuousAt
      exact (hc.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont 0 m (le_refl 0) (Nat.cast_nonneg m))
      (hcont m (m + 1 : ℕ) (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m))]

/-- Helper: trapezoidal sum of `log (s + k)`. -/
lemma sum_avg_log_add (s : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
      (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 =
    (∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ))) -
      (Complex.log s + Complex.log (s + (n : ℂ))) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1)]
    ring

/-- Sum of Euler-Maclaurin steps from `0` to `n - 1`. -/
lemma em_sum {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ)) =
      (s + (n : ℂ) + 1 / 2) * Complex.log (s + (n : ℂ)) - (n : ℂ) - (s - 1 / 2) * Complex.log s +
        ∑ k ∈ Finset.range n,
          ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 := by
  have hsum_step :
      ∑ k ∈ Finset.range n,
        ((Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 -
          ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ))) =
      ∑ k ∈ Finset.range n,
        ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => em_step hs k
  rw [Finset.sum_sub_distrib, sum_avg_log_add, sum_integral_log_add hs, integral_log_add hs n] at hsum_step
  linear_combination hsum_step

/-- Uniform bound on the Euler-Maclaurin remainder `R_n(s)`. -/
lemma rem_bound {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 0 < t) (n : ℕ) :
    ‖∑ k ∈ Finset.range n,
      ∫ u : ℝ in (0 : ℝ)..1,
        (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (((σ : ℂ) - t * I) + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
      Real.pi / (16 * t) := by
  set s : ℂ := (σ : ℂ) - t * I
  have hterm : ∀ k : ℕ,
      ‖∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
        (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
    intro k
    have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖(((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
          (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
      intro u hu
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have hnum : |(u ^ 2 - u) / 2| ≤ 1 / 8 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u - 1 / 2), hu.1, hu.2]
      have hden_eq : ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2 = (σ + (k : ℝ) + u) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [s, add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one,
          sub_zero, natCast_re, add_im, sub_im, ofReal_im, mul_im, natCast_im, zero_sub,
          add_zero]
        ring
      have hden_ge : ((k : ℝ) + 1) ^ 2 + t ^ 2 ≤ ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2 := by
        rw [hden_eq]
        have h1 : (k : ℝ) + 1 ≤ σ + (k : ℝ) + u := by linarith [hu.1]
        have h2 : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith
      have hden_pos : 0 < ((k : ℝ) + 1) ^ 2 + t ^ 2 := by positivity
      calc |(u ^ 2 - u) / 2| / ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2
          ≤ (1 / 8) / (((k : ℝ) + 1) ^ 2 + t ^ 2) :=
            div_le_div₀ (by norm_num) hnum hden_pos hden_ge
        _ = (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)))
      (fun u hu => hbd u (by rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu))
    simpa using h
  have hstep_int : ∀ k : ℕ,
      1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) ≤ ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hmono : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) ≤ 1 / (x ^ 2 + t ^ 2) := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      have hx1 : x ≤ (k : ℝ) + 1 := by exact_mod_cast hx.2
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      apply Continuous.intervalIntegrable
      refine continuous_const.div (by fun_prop) (fun x => by positivity)
    have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint hmono
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_int :
      ∑ k ∈ Finset.range n, ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) =
        ∫ x : ℝ in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + t ^ 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume a b := by
        intro a b; apply Continuous.intervalIntegrable
        exact continuous_const.div (by fun_prop) (fun x => by positivity)
      exact intervalIntegral.integral_add_adjacent_intervals (hint 0 m) (hint m (m + 1 : ℕ))
  have harctan : ∫ x : ℝ in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + t ^ 2) = Real.arctan ((n : ℝ) / t) / t := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun y : ℝ => Real.arctan (y / t) / t) (1 / (x ^ 2 + t ^ 2)) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ => y / t) (1 / t) x :=
        (hasDerivAt_id x).div_const t
      have hd2 := (Real.hasDerivAt_arctan (x / t)).comp x hd1
      have hd3 := hd2.div_const t
      have hval : 1 / (1 + (x / t) ^ 2) * (1 / t) / t = 1 / (x ^ 2 + t ^ 2) := by
        have hpos : (1 : ℝ) + (x / t) ^ 2 ≠ 0 := by positivity
        have hpos2 : x ^ 2 + t ^ 2 ≠ 0 := by positivity
        field_simp [ht.ne', hpos, hpos2]
        ring
      exact hval ▸ hd3
    have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume 0 (n : ℝ) := by
      apply Continuous.intervalIntegrable
      exact continuous_const.div (by fun_prop) (fun x => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  calc ‖∑ k ∈ Finset.range n,
          ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖
      ≤ ∑ k ∈ Finset.range n,
          ‖∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (1 / 8 : ℝ) * ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 8 : ℝ) * ∑ k ∈ Finset.range n,
          ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hstep_int k) (by norm_num)
    _ = (1 / 8 : ℝ) * (Real.arctan ((n : ℝ) / t) / t) := by rw [hsum_int, harctan]
    _ ≤ (1 / 8 : ℝ) * ((Real.pi / 2) / t) := by
        have hlt := (Real.arctan_lt_pi_div_two ((n : ℝ) / t)).le
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlt ht.le) (by norm_num)
    _ = Real.pi / (16 * t) := by ring

/-- `log (s + n) = log (1 + s / n) + log n` when `0 < s.re` and `0 < n`. -/
lemma log_add_nat {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    Complex.log (s + (n : ℂ)) = Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1_re : 0 < (1 + s / (n : ℂ)).re := by
    rw [add_re, one_re, ← Complex.ofReal_natCast, div_ofReal_re]
    positivity
  have h1_ne : 1 + s / (n : ℂ) ≠ 0 := ne_zero_of_re_pos h1_re
  have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have him : (Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [add_im, hlog_n, ofReal_im, add_zero, Complex.log_im]
    exact Complex.arg_mem_Ioc _
  rw [← Complex.log_exp him.1 him.2, Complex.exp_add, Complex.exp_log h1_ne, Complex.exp_log hn0]
  congr 1
  field_simp [hn0]
  ring

/-- Limit `(s + n + 1/2) * log (1 + s / n) → s` as `n → ∞`. -/
lemma tendsto_mul_log_one_add_div (s : ℂ) :
    Tendsto (fun n : ℕ => (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 s) := by
  have hdiv : Tendsto (fun n : ℕ => s / (n : ℂ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hc : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hr
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun n => by simp
    simpa [div_eq_mul_inv] using h0.const_mul s
  have hlog0 : Tendsto (fun n : ℕ => Complex.log (1 + s / (n : ℂ))) atTop (𝓝 0) := by
    have hc : ContinuousAt Complex.log 1 :=
      (Complex.hasDerivAt_log (Or.inl (by norm_num))).continuousAt
    have h1 : Tendsto (fun n : ℕ => 1 + s / (n : ℂ)) atTop (𝓝 1) := by
      simpa using hdiv.const_add 1
    have hcomp : Tendsto (fun n : ℕ => Complex.log (1 + s / (n : ℂ))) atTop (𝓝 (Complex.log 1)) :=
      hc.tendsto.comp h1
    rwa [Complex.log_one] at hcomp
  have hpart1 : Tendsto (fun n : ℕ => (s + 1 / 2) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 0) := by
    simpa using hlog0.const_mul (s + 1 / 2)
  have hpart2 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 s) := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hslope : Tendsto (fun z : ℂ => z⁻¹ * Complex.log (1 + z)) (𝓝[≠] 0) (𝓝 1) := by
        have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) 1 0 :=
          (hasDerivAt_id (0 : ℂ)).const_add 1
        have hslit : ((1 : ℂ) + 0) ∈ slitPlane := Or.inl (by norm_num)
        have hd : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) (((1 : ℂ) + 0)⁻¹ * 1) 0 :=
          (Complex.hasDerivAt_log hslit).comp 0 h1
        have hd' : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) 1 0 := by
          simpa using hd
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd'
        refine hd'.congr fun z => ?_
        simp [smul_eq_mul, Complex.log_one]
      have hdiv_nhds : Tendsto (fun n : ℕ => s / (n : ℂ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hdiv, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact div_ne_zero hs0 (Nat.cast_ne_zero.mpr hn.ne')
      have hcomp := (hslope.comp hdiv_nhds).const_mul s
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Function.comp_apply]
      field_simp [hs0, hn0]
  have hadd := hpart1.add hpart2
  rw [zero_add] at hadd
  refine hadd.congr fun n => by ring

/-- Complex Stirling approximation for `Γ(σ - it)` with `1 ≤ σ` and `2 ≤ t`. -/
lemma gamma_stirling {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 2 ≤ t) :
    ‖Complex.Gamma ((σ : ℂ) - (t : ℂ) * I) -
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp ((((σ : ℂ) - (t : ℂ) * I) - 1 / 2) * Complex.log ((σ : ℂ) - (t : ℂ) * I) -
          ((σ : ℂ) - (t : ℂ) * I))‖ ≤
      (Real.exp 1 * Real.pi / (16 * t)) *
        ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp ((((σ : ℂ) - (t : ℂ) * I) - 1 / 2) * Complex.log ((σ : ℂ) - (t : ℂ) * I) -
            ((σ : ℂ) - (t : ℂ) * I))‖ := by
  set s : ℂ := (σ : ℂ) - (t : ℂ) * I
  set M : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp ((s - 1 / 2) * Complex.log s - s)
  have hs_re : 0 < s.re := by
    have : s.re = σ := by simp [s]
    linarith
  have ht_pos : 0 < t := by linarith
  let R : ℕ → ℂ := fun n => ∑ k ∈ Finset.range n,
    ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2
  let Mn : ℕ → ℂ := fun n =>
    ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp ((s - 1 / 2) * Complex.log s - (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ)))
  have hMn_tendsto : Tendsto Mn atTop (𝓝 M) := by
    have hst : Tendsto (fun n : ℕ => ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ)) atTop
        (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
      have hr : Tendsto (fun n : ℕ => Stirling.stirlingSeq n * Real.sqrt 2) atTop
          (𝓝 (Real.sqrt Real.pi * Real.sqrt 2)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.mul_const (Real.sqrt 2)
      have heq : Real.sqrt Real.pi * Real.sqrt 2 = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm]
      rw [heq] at hr
      exact (Complex.continuous_ofReal.tendsto _).comp hr
    have hexp : Tendsto (fun n : ℕ =>
        Complex.exp ((s - 1 / 2) * Complex.log s - (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ))))
        atTop (𝓝 (Complex.exp ((s - 1 / 2) * Complex.log s - s))) :=
      (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_mul_log_one_add_div s))
    exact hst.mul hexp
  have hseq_eq : ∀ n : ℕ, 0 < n → Complex.GammaSeq s n = Mn n * Complex.exp (-R n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hprod : ∏ k ∈ Finset.range (n + 1), (s + (k : ℂ)) =
        Complex.exp (∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ))) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hre : 0 < (s + (k : ℂ)).re := by
        simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (Complex.exp_log (ne_zero_of_re_pos hre)).symm
    have hfac_real : (n.factorial : ℝ) =
        Stirling.stirlingSeq n * Real.sqrt 2 * Real.exp (((n : ℝ) + 1 / 2) * Real.log n - n) := by
      have hst : Stirling.stirlingSeq n * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) = (n.factorial : ℝ) := by
        unfold Stirling.stirlingSeq
        exact div_mul_cancel₀ _ (by positivity)
      have hexp_eq : Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n =
          Real.exp (((n : ℝ) + 1 / 2) * Real.log n - n) := by
        rw [Real.exp_sub, mul_comm ((n : ℝ) + 1 / 2), Real.exp_mul, Real.exp_log hn_pos,
          Real.rpow_add hn_pos, Real.rpow_natCast, div_pow, ← Real.exp_nat_mul, mul_one,
          Real.sqrt_eq_rpow]
        ring
      rw [← hst, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hexp_eq]
      ring
    have hfac : ((n.factorial : ℕ) : ℂ) =
        ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
          Complex.exp (((n : ℂ) + 1 / 2) * Complex.log (n : ℂ) - (n : ℂ)) := by
      have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      rw [← Complex.ofReal_natCast, hfac_real, Complex.ofReal_mul, Complex.ofReal_exp, hlog_n]
      congr 2
      push_cast; ring
    have hcpow : (n : ℂ) ^ s = Complex.exp (s * Complex.log (n : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hn0, mul_comm]
    rw [Complex.GammaSeq, hprod, hcpow, hfac, em_sum hs_re n, log_add_nat hs_re hn]
    have hcancel :
        Complex.exp (s * Complex.log (n : ℂ)) *
            (((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
              Complex.exp (((n : ℂ) + 1 / 2) * Complex.log (n : ℂ) - (n : ℂ))) /
          Complex.exp ((s + (n : ℂ) + 1 / 2) * (Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ)) -
            (n : ℂ) - (s - 1 / 2) * Complex.log s + R n) =
        Mn n * Complex.exp (-R n) := by
      dsimp only [Mn]
      rw [mul_left_comm, ← Complex.exp_add, mul_div_assoc, ← Complex.exp_sub,
        mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    exact hcancel
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ‖Complex.GammaSeq s n - Mn n‖ ≤ (Real.exp 1 * Real.pi / (16 * t)) * ‖Mn n‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hseq_eq n hn]
    have hsub : Mn n * Complex.exp (-R n) - Mn n = Mn n * (Complex.exp (-R n) - 1) := by ring
    rw [hsub, norm_mul, mul_comm ‖Mn n‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hR : ‖-R n‖ ≤ Real.pi / (16 * t) := by
      rw [norm_neg]; exact rem_bound hσ ht_pos n
    have hR1 : ‖-R n‖ ≤ 1 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have : Real.pi / (16 * t) ≤ 4 / 32 := by
        calc Real.pi / (16 * t) ≤ 4 / (16 * t) := div_le_div_of_nonneg_right hpi.le (by positivity)
          _ ≤ 4 / (16 * 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ = 4 / 32 := by norm_num
      linarith
    calc ‖Complex.exp (-R n) - 1‖ ≤ Real.exp ‖-R n‖ * ‖-R n‖ := norm_exp_sub_one_le _
      _ ≤ Real.exp 1 * (Real.pi / (16 * t)) :=
          mul_le_mul (Real.exp_le_exp.mpr hR1) hR (norm_nonneg _) (Real.exp_pos 1).le
      _ = Real.exp 1 * Real.pi / (16 * t) := by ring
  have hlhs : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n - Mn n‖) atTop (𝓝 ‖Complex.Gamma s - M‖) :=
    ((Complex.GammaSeq_tendsto_Gamma s).sub hMn_tendsto).norm
  have hrhs : Tendsto (fun n : ℕ => (Real.exp 1 * Real.pi / (16 * t)) * ‖Mn n‖) atTop
      (𝓝 ((Real.exp 1 * Real.pi / (16 * t)) * ‖M‖)) :=
    hMn_tendsto.norm.const_mul _
  exact le_of_tendsto_of_tendsto hlhs hrhs hle_ev

/-- Elementary bound `0 ≤ x - arctan x ≤ x^3 / 3` for `0 ≤ x`. -/
lemma sub_arctan_le {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => y - Real.arctan y) (u ^ 2 / (1 + u ^ 2)) u := by
    intro u _
    have h := (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
    have hval : 1 - 1 / (1 + u ^ 2) = u ^ 2 / (1 + u ^ 2) := by
      have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    exact hval ▸ h
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 2 / (1 + u ^ 2)) volume 0 x := by
    apply Continuous.intervalIntegrable
    exact (continuous_pow 2).div (by fun_prop) (fun u => by positivity)
  have heq : ∫ u : ℝ in (0 : ℝ)..x, u ^ 2 / (1 + u ^ 2) = x - Real.arctan x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
  rw [← heq]
  constructor
  · exact intervalIntegral.integral_nonneg hx fun u _ => by positivity
  · have hcube : ∫ u : ℝ in (0 : ℝ)..x, u ^ 2 = x ^ 3 / 3 := by
      rw [integral_pow]; norm_num
    rw [← hcube]
    refine intervalIntegral.integral_mono_on hx hint ((continuous_pow 2).intervalIntegrable 0 x) ?_
    intro u _
    exact div_le_self (sq_nonneg u) (by linarith [sq_nonneg u])

/-- Exact argument of `5/4 - t * I` for `t > 0`: `-π/2 + arctan (5 / (4 * t))`. -/
lemma arg_five_fourths_sub {t : ℝ} (ht : 0 < t) :
    (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I).arg = -Real.pi / 2 + Real.arctan (5 / (4 * t)) := by
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I
  set α : ℝ := Real.arctan (5 / (4 * t))
  set θ : ℝ := -Real.pi / 2 + α
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by positivity)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
  have hs_norm_pos : 0 < ‖s‖ := by
    rw [norm_pos_iff]
    exact ne_zero_of_re_pos (by simp [s])
  have hs_norm_ne : ‖s‖ ≠ 0 := hs_norm_pos.ne'
  have hnorm_sq : ‖s‖ ^ 2 = t ^ 2 * (1 + (5 / (4 * t)) ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [s]
    field_simp [ht.ne']; ring
  have hnorm_eq : ‖s‖ = t * Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by
    have h1 : ‖s‖ ^ 2 = (t * Real.sqrt (1 + (5 / (4 * t)) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp h1
  have hcos : Real.cos θ = (5 / 4 : ℝ) / ‖s‖ := by
    have h1 : Real.cos θ = Real.sin α := by
      dsimp only [θ]; rw [show -Real.pi / 2 + α = α - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rw [h1, Real.sin_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by positivity
    field_simp [ht.ne', hsq_pos.ne']
  have hsin : Real.sin θ = -t / ‖s‖ := by
    have h1 : Real.sin θ = -Real.cos α := by
      dsimp only [θ]; rw [show -Real.pi / 2 + α = α - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    rw [h1, Real.cos_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by positivity
    field_simp [ht.ne', hsq_pos.ne']
  have hs_eq : s = (‖s‖ : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp only [s, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, sub_re,
        mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      exact (mul_div_cancel₀ (5 / 4 : ℝ) hs_norm_ne).symm
    · simp only [s, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, sub_im,
        mul_zero, mul_one, add_zero, zero_mul, zero_add]
      rw [mul_div_cancel₀ (-t) hs_norm_ne]; ring
  rw [hs_eq]
  exact Complex.arg_mul_cos_add_sin_mul_I hs_norm_pos hθ_mem

/-- Helper: `Real.exp (3 / 2) ≤ 5`. -/
lemma exp_three_halves_le_five : Real.exp (3 / 2 : ℝ) ≤ 5 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 1 ^ 3 < 25 := by nlinarith [sq_nonneg (Real.exp 1)]
  have hlt2 : Real.exp (3 / 2 : ℝ) ^ 2 < 5 ^ 2 := by linarith
  nlinarith [Real.exp_pos (3 / 2)]

/-- Main theorem: Complex Stirling asymptotic for `H1`. -/
theorem main_h1 :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - (t : ℂ) * I)) * Gamma (5 / 4 - (t : ℂ) * I) *
          cos (Real.pi * (5 / 4 - (t : ℂ) * I) / 2) -
        (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))‖ ≤
        C * t ^ (-(1 / 4) : ℝ) := by
  refine ⟨100, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I
  have hs_cast : (5 / 4 : ℂ) - (t : ℂ) * I = s := by dsimp only [s]; push_cast; rfl
  set M : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp ((s - 1 / 2) * Complex.log s - s)
  set P : ℂ := (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))
  have hP_norm : ‖P‖ = (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) := by
    dsimp only [P]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp]
    simp
  set w : ℂ := ((Real.pi * t / 2 : ℝ) : ℂ) + ((5 * Real.pi / 8 : ℝ) : ℂ) * I
  have h2cos : 2 * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.exp w * (1 + Complex.exp (-2 * w)) := by
    rw [Complex.cos]
    have h1 : (Real.pi : ℂ) * s / 2 * I = w := by
      dsimp only [s, w]; push_cast; ring_nf; simp [I_sq]; ring
    have h2 : -((Real.pi : ℂ) * s / 2) * I = -w := by
      calc -((Real.pi : ℂ) * s / 2) * I = -((Real.pi : ℂ) * s / 2 * I) := by ring
        _ = -w := by rw [h1]
    rw [h1, h2, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 2; ring
  set δ_re : ℝ := (1 / 2) * Real.log (1 + 25 / (16 * t ^ 2))
  set δ_im : ℝ := Real.arctan (5 / (4 * t))
  have hlog_s_re : (Complex.log s).re = Real.log t + δ_re := by
    rw [Complex.log_re]
    have hnorm_sq : ‖s‖ ^ 2 = t ^ 2 * (1 + 25 / (16 * t ^ 2)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [s]
      field_simp [ht_pos.ne']; ring
    have hnorm : ‖s‖ = t * Real.sqrt (1 + 25 / (16 * t ^ 2)) := by
      have h1 : ‖s‖ ^ 2 = (t * Real.sqrt (1 + 25 / (16 * t ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
      exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp h1
    rw [hnorm, Real.log_mul ht_pos.ne' (by positivity), Real.log_sqrt (by positivity)]
    dsimp only [δ_re]; ring
  have hlog_s_im : (Complex.log s).im = -Real.pi / 2 + δ_im := by
    rw [Complex.log_im]; exact arg_five_fourths_sub ht_pos
  set E : ℂ := (((3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) : ℝ) : ℂ) +
    (((3 / 4 : ℝ) * δ_im - t * δ_re : ℝ) : ℂ) * I
  have hM_prod :
      (2 * Real.pi : ℂ) ^ (-s) * M * Complex.exp w = P * Complex.exp E := by
    have hcpow : (2 * Real.pi : ℂ) ^ (-s) = Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h2pi_pos.ne')]
      have : Complex.log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log h2pi_pos.le]
      rw [this, mul_comm]
    have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        Complex.exp (((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi_pos]
      congr 1; ring
    have hP_exp : P = Complex.exp
        ((((3 / 4 : ℝ) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) -
          (((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) := by
      dsimp only [P]
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.rpow_def_of_pos (by positivity),
        mul_comm (Real.log (t / (2 * Real.pi))) (3 / 4 : ℝ), Complex.exp_neg, ← div_eq_mul_inv]
    dsimp only [M]
    rw [hcpow, hsqrt, hP_exp]
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlog_div : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht_pos.ne' h2pi_pos.ne'
    rw [hlog_div]
    have hreE : E.re = (3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) := by
      dsimp only [E]; rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]
    have himE : E.im = (3 / 4 : ℝ) * δ_im - t * δ_re := by
      dsimp only [E]; rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul, add_zero]
    have hreS : s.re = 5 / 4 := by simp [s]
    have himS : s.im = -t := by simp [s]
    have hreW : w.re = Real.pi * t / 2 := by simp [w]
    have himW : w.im = 5 * Real.pi / 8 := by simp [w]
    apply Complex.ext
    · simp only [add_re, sub_re, mul_re, neg_re, add_im, sub_im, neg_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, hreE, hreS, himS, hreW, hlog_s_re, hlog_s_im,
        div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div]
      field_simp [ht_pos.ne']
      ring
    · simp only [add_im, sub_im, mul_im, neg_im, add_re, sub_re, neg_re, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, himE, hreS, himS, himW, hlog_s_re,
        hlog_s_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div]
      ring
  have hδre : 0 ≤ δ_re ∧ δ_re ≤ 25 / (32 * t ^ 2) := by
    dsimp only [δ_re]
    constructor
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 25 / (16 * t ^ 2) by positivity]))
    · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 25 / (16 * t ^ 2) by positivity)
      have hring : (1 / 2 : ℝ) * (25 / (16 * t ^ 2)) = 25 / (32 * t ^ 2) := by ring
      linarith
  have hδim_sub := sub_arctan_le (show (0 : ℝ) ≤ 5 / (4 * t) by positivity)
  have hδim_pos : 0 ≤ δ_im := Real.arctan_nonneg.mpr (by positivity)
  have hδim_le : δ_im ≤ 5 / (4 * t) := by linarith [hδim_sub.1]
  have hE_re : |E.re| ≤ 2 / t ^ 2 := by
    have hre : E.re = (3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) := by
      dsimp only [E]; rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]
    rw [hre, abs_le]
    have h1 : 0 ≤ (3 / 4 : ℝ) * δ_re := by linarith [hδre.1]
    have h2 : (3 / 4 : ℝ) * δ_re ≤ 75 / (128 * t ^ 2) := by
      have hr : (3 / 4 : ℝ) * (25 / (32 * t ^ 2)) = 75 / (128 * t ^ 2) := by ring
      linarith [hδre.2]
    have h3 : t * (δ_im - 5 / (4 * t)) ≤ 0 := by nlinarith [hδim_sub.1]
    have h4 : -(125 / (192 * t ^ 2)) ≤ t * (δ_im - 5 / (4 * t)) := by
      have hpow : (5 / (4 * t)) ^ 3 / 3 = 125 / (192 * t ^ 3) := by ring
      have hsub : 5 / (4 * t) - δ_im ≤ 125 / (192 * t ^ 3) := by linarith [hδim_sub.2]
      have hmul : t * (5 / (4 * t) - δ_im) ≤ t * (125 / (192 * t ^ 3)) :=
        mul_le_mul_of_nonneg_left hsub ht_pos.le
      have hsimp : t * (125 / (192 * t ^ 3)) = 125 / (192 * t ^ 2) := by field_simp [ht_pos.ne']
      linarith
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    constructor
    · have : 125 / (192 * t ^ 2) ≤ 2 / t ^ 2 := by
        have : 125 / (192 * t ^ 2) = (125 / 192 : ℝ) / t ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht2.le
      linarith
    · have : 75 / (128 * t ^ 2) ≤ 2 / t ^ 2 := by
        have : 75 / (128 * t ^ 2) = (75 / 128 : ℝ) / t ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht2.le
      linarith
  have hE_im : |E.im| ≤ 2 / t := by
    have him : E.im = (3 / 4 : ℝ) * δ_im - t * δ_re := by
      dsimp only [E]; rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul, add_zero]
    rw [him, abs_le]
    have h1 : 0 ≤ (3 / 4 : ℝ) * δ_im := by linarith
    have h2 : (3 / 4 : ℝ) * δ_im ≤ 15 / (16 * t) := by
      have hr : (3 / 4 : ℝ) * (5 / (4 * t)) = 15 / (16 * t) := by ring
      linarith
    have h3 : 0 ≤ t * δ_re := mul_nonneg ht_pos.le hδre.1
    have h4 : t * δ_re ≤ 25 / (32 * t) := by
      have hm := mul_le_mul_of_nonneg_left hδre.2 ht_pos.le
      have hs : t * (25 / (32 * t ^ 2)) = 25 / (32 * t) := by field_simp [ht_pos.ne']
      linarith
    constructor
    · have : 25 / (32 * t) ≤ 2 / t := by
        have : 25 / (32 * t) = (25 / 32 : ℝ) / t := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht_pos.le
      linarith
    · have : 15 / (16 * t) ≤ 2 / t := by
        have : 15 / (16 * t) = (15 / 16 : ℝ) / t := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht_pos.le
      linarith
  have hE_norm : ‖E‖ ≤ 3 / t := by
    have h1 := Complex.norm_le_abs_re_add_abs_im E
    have h2 : 2 / t ^ 2 ≤ 1 / t := by
      have : 2 / t ^ 2 = (2 / t) / t := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by rw [div_le_one ht_pos]; linarith) ht_pos.le
    have h3 : 1 / t + 2 / t = 3 / t := by ring
    linarith
  have hE_norm_le : ‖E‖ ≤ 3 / 2 := by
    have : 3 / t ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    linarith
  have hw_norm : ‖Complex.exp (-2 * w)‖ ≤ 1 / t := by
    rw [Complex.norm_exp]
    have hre : (-2 * w).re = -(Real.pi * t) := by simp [w]; ring
    rw [hre, Real.exp_neg]
    have hge : t ≤ Real.exp (Real.pi * t) := by
      have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := by
        linarith [Real.add_one_le_exp (Real.pi * t)]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le ht_pos hge
  have hexpE_le : Real.exp ‖E‖ ≤ 5 :=
    (Real.exp_le_exp.mpr hE_norm_le).trans exp_three_halves_le_five
  have hfac_err : ‖Complex.exp E * (1 + Complex.exp (-2 * w)) - 1‖ ≤ 20 / t := by
    have hsplit : Complex.exp E * (1 + Complex.exp (-2 * w)) - 1 =
        (Complex.exp E - 1) + Complex.exp E * Complex.exp (-2 * w) := by ring
    rw [hsplit]
    have hterm1 : ‖Complex.exp E - 1‖ ≤ 15 / t := by
      calc ‖Complex.exp E - 1‖ ≤ Real.exp ‖E‖ * ‖E‖ := norm_exp_sub_one_le E
        _ ≤ 5 * (3 / t) := mul_le_mul hexpE_le hE_norm (norm_nonneg E) (by norm_num)
        _ = 15 / t := by ring
    have hterm2 : ‖Complex.exp E * Complex.exp (-2 * w)‖ ≤ 5 / t := by
      rw [norm_mul, Complex.norm_exp]
      have hre_le : Real.exp E.re ≤ Real.exp ‖E‖ := Real.exp_le_exp.mpr (Complex.re_le_norm E)
      calc Real.exp E.re * ‖Complex.exp (-2 * w)‖
          ≤ 5 * (1 / t) := mul_le_mul (hre_le.trans hexpE_le) hw_norm (norm_nonneg _) (by norm_num)
        _ = 5 / t := by ring
    calc ‖(Complex.exp E - 1) + Complex.exp E * Complex.exp (-2 * w)‖
        ≤ ‖Complex.exp E - 1‖ + ‖Complex.exp E * Complex.exp (-2 * w)‖ := norm_add_le _ _
      _ ≤ 15 / t + 5 / t := add_le_add hterm1 hterm2
      _ = 20 / t := by ring
  have hstirl : ‖Complex.Gamma s - M‖ ≤ (Real.exp 1 * Real.pi / (16 * t)) * ‖M‖ :=
    gamma_stirling (σ := 5 / 4) (by norm_num) ht
  have hmain_split :
      2 * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos ((Real.pi : ℂ) * s / 2) - P =
        ((2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w)))) +
        P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1) := by
    have h1 : 2 * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos ((Real.pi : ℂ) * s / 2) =
        (2 * Real.pi : ℂ) ^ (-s) * Gamma s * (2 * cos ((Real.pi : ℂ) * s / 2)) := by ring
    rw [h1, h2cos]
    have h2 : (2 * Real.pi : ℂ) ^ (-s) * M * (Complex.exp w * (1 + Complex.exp (-2 * w))) =
        P * (Complex.exp E * (1 + Complex.exp (-2 * w))) := by
      calc (2 * Real.pi : ℂ) ^ (-s) * M * (Complex.exp w * (1 + Complex.exp (-2 * w)))
          = ((2 * Real.pi : ℂ) ^ (-s) * M * Complex.exp w) * (1 + Complex.exp (-2 * w)) := by ring
        _ = (P * Complex.exp E) * (1 + Complex.exp (-2 * w)) := by rw [hM_prod]
        _ = P * (Complex.exp E * (1 + Complex.exp (-2 * w))) := by ring
    linear_combination h2
  have hnorm_M_prod : ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖M‖ * ‖Complex.exp w‖ ≤ 5 * ‖P‖ := by
    have h := congrArg norm hM_prod
    simp only [norm_mul] at h
    rw [h, mul_comm ‖P‖]
    have hexp_le : ‖Complex.exp E‖ ≤ 5 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr (Complex.re_le_norm E)).trans hexpE_le
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg P)
  have h1plus_le : ‖1 + Complex.exp (-2 * w)‖ ≤ 2 := by
    calc ‖1 + Complex.exp (-2 * w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * w)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / t := by simpa using hw_norm
      _ ≤ 2 := by
        have : 1 / t ≤ 1 := by rw [div_le_one ht_pos]; linarith
        linarith
  have hpartA :
      ‖(2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w)))‖ ≤
        (10 / t) * ‖P‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    have hcoeff : Real.exp 1 * Real.pi / (16 * t) ≤ 1 / t := by
      have he := Real.exp_one_lt_d9
      have hpi := Real.pi_lt_four
      have hnum : Real.exp 1 * Real.pi ≤ 16 := by nlinarith [Real.exp_pos 1, Real.pi_pos]
      have : Real.exp 1 * Real.pi / (16 * t) = (Real.exp 1 * Real.pi / 16) / t := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
    calc ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖Gamma s - M‖ * (‖Complex.exp w‖ * ‖1 + Complex.exp (-2 * w)‖)
        ≤ ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ((1 / t) * ‖M‖) * (‖Complex.exp w‖ * 2) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hstirl.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg M))) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h1plus_le (norm_nonneg _))
            (by positivity) (by positivity)
      _ = (2 / t) * (‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖M‖ * ‖Complex.exp w‖) := by ring
      _ ≤ (2 / t) * (5 * ‖P‖) := mul_le_mul_of_nonneg_left hnorm_M_prod (by positivity)
      _ = (10 / t) * ‖P‖ := by ring
  have hpartB : ‖P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1)‖ ≤ (20 / t) * ‖P‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hfac_err (norm_nonneg P)
  have hP_le : ‖P‖ / t ≤ t ^ (-(1 / 4) : ℝ) := by
    rw [hP_norm]
    have hdiv_le : (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) ≤ t ^ (3 / 4 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact div_le_self ht_pos.le hge1
    calc (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t
        ≤ t ^ (3 / 4 : ℝ) / t := div_le_div_of_nonneg_right hdiv_le ht_pos.le
      _ = t ^ (-(1 / 4) : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_sub ht_pos]
        norm_num
  rw [hs_cast, hmain_split]
  calc ‖(2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w))) +
          P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1)‖
      ≤ (10 / t) * ‖P‖ + (20 / t) * ‖P‖ := (norm_add_le _ _).trans (add_le_add hpartA hpartB)
    _ = 30 * (‖P‖ / t) := by ring
    _ ≤ 30 * t ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_left hP_le (by norm_num)
    _ ≤ 100 * t ^ (-(1 / 4) : ℝ) := by
      have : (0 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht_pos.le _
      linarith

end
end StirlingH1


theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H1 :=
  StirlingH1.main_h1
