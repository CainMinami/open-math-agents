import OMAStatements.S_mo_439555_c2
import Mathlib

/-!
Asymptotics of the normal quasi-range `X_(n) - X_(n-1)`: moments, variance and law, with error terms.
Credit: @pankajarm. The leading terms are due to Iosif Pinelis (https://mathoverflow.net/a/439895).
-/

namespace QR439555
open MeasureTheory ProbabilityTheory Filter Asymptotics Set Real OMA.S_mo_439555_c2

/-- standard normal law -/
noncomputable abbrev nu : Measure ℝ := gaussianReal 0 1
/-- its distribution function -/
noncomputable abbrev F : ℝ → ℝ := fun x => cdf nu x

lemma F_nonneg (x : ℝ) : 0 ≤ F x := cdf_nonneg _ _
lemma F_le_one (x : ℝ) : F x ≤ 1 := cdf_le_one _ _
lemma F_mono : Monotone F := monotone_cdf _
lemma F_meas : Measurable F := F_mono.measurable

lemma pdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

lemma pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  have : gaussianPDFReal 0 1 = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext pdf_eq
  rw [this]; fun_prop

lemma F_eq (x : ℝ) : F x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  have h : F x = nu.real (Iic x) := cdf_eq_real _ _
  rw [h, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)]

lemma F_sub (x y : ℝ) : F y - F x = ∫ z in x..y, gaussianPDFReal 0 1 z := by
  rw [F_eq, F_eq]
  exact intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn

lemma F_deriv (x : ℝ) : HasDerivAt F (gaussianPDFReal 0 1 x) x := by
  have h : F = fun y => (∫ z in (0:ℝ)..y, gaussianPDFReal 0 1 z) + F 0 := by
    funext y; rw [← F_sub]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (pdf_cont.intervalIntegrable _ _)
    (pdf_cont.stronglyMeasurableAtFilter _ _) pdf_cont.continuousAt).add_const _

lemma exp_int (s : ℝ) : ∫ y, exp (s * y) ∂nu = exp (s ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
  simpa [mgf] using h

lemma exp_integrable (s : ℝ) : Integrable (fun y => exp (s * y)) nu :=
  integrable_exp_mul_gaussianReal s

lemma pow_integrable (m : ℕ) : Integrable (fun y => F y ^ m) nu := by
  refine Integrable.of_bound (F_meas.pow_const m).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (F_nonneg y) m)]
  exact pow_le_one₀ (F_nonneg y) (F_le_one y)

/-- the total mass of the density of the maximum -/
lemma mass (m : ℕ) : ((m:ℝ) + 1) * ∫ y, F y ^ m ∂nu = 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  have hd : ∀ x, HasDerivAt (fun y => F y ^ (m+1))
      (((m:ℝ) + 1) * (gaussianPDFReal 0 1 x • F x ^ m)) x := by
    intro x
    have := (F_deriv x).pow (m+1)
    refine this.congr_deriv ?_
    simp only [smul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
  have hi : Integrable (fun x => ((m:ℝ) + 1) * (gaussianPDFReal 0 1 x • F x ^ m)) := by
    apply Integrable.const_mul
    simp only [smul_eq_mul]
    refine (integrable_gaussianPDFReal 0 1).mul_bdd (c := 1)
      (F_meas.pow_const m).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (F_nonneg y) m)]
    exact pow_le_one₀ (F_nonneg y) (F_le_one y)
  have h0 : Tendsto (fun y => F y ^ (m+1)) atBot (nhds 0) := by
    simpa using (tendsto_cdf_atBot nu).pow (m+1)
  have h1 : Tendsto (fun y => F y ^ (m+1)) atTop (nhds 1) := by
    simpa using (tendsto_cdf_atTop nu).pow (m+1)
  rw [integral_of_hasDerivAt_of_tendsto hd hi h0 h1]; simp

/-- tail of the quasi-range of a sample of size `m+2` -/
noncomputable def S (m : ℕ) (t : ℝ) : ℝ := ((m:ℝ) + 2) * ∫ z, F (z - t) ^ (m+1) ∂nu

lemma S_shift (m : ℕ) (t : ℝ) :
    S m t = ((m:ℝ) + 2) * ∫ y, F y ^ (m+1) * exp (-t * y - t ^ 2 / 2) ∂nu := by
  unfold S
  congr 1
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self _ t]
  congr 1; funext y
  simp only [smul_eq_mul, add_sub_cancel_right, pdf_eq]
  have : exp (-(y + t) ^ 2 / 2) = exp (-y ^ 2 / 2) * exp (-t * y - t ^ 2 / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [this]; ring

lemma shift_integrable (m : ℕ) (t : ℝ) :
    Integrable (fun y => F y ^ m * exp (-t * y - t ^ 2 / 2)) nu := by
  have h : Integrable (fun y => exp (-t * y - t ^ 2 / 2)) nu := by
    have := (exp_integrable (-t)).mul_const (exp (-(t ^ 2 / 2)))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [← exp_add]; congr 1
  refine h.bdd_mul (c := 1) (F_meas.pow_const m).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (F_nonneg y) m)]
  exact pow_le_one₀ (F_nonneg y) (F_le_one y)

lemma chernoff (b y : ℝ) (hb : 0 ≤ b) : F y ≤ exp (b ^ 2 / 2 + b * y) := by
  have h : F y = nu.real {x | id x ≤ y} := cdf_eq_real _ _
  rw [h]
  refine (measure_le_le_exp_mul_mgf (t := -b) y (by linarith)
    (by simpa using exp_integrable (-b))).trans (le_of_eq ?_)
  rw [mgf_id_gaussianReal, ← exp_add]; congr 1; simp; ring

lemma S_upper (m : ℕ) (t a b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    S m t ≤ exp (-t * a) + ((m:ℝ) + 2) * (F a ^ m * exp (b ^ 2 - b * t)) := by
  rw [S_shift]
  have key : ∫ y, F y ^ (m+1) * exp (-t * y - t ^ 2 / 2) ∂nu ≤
      ∫ y, (F y ^ (m+1) * exp (-t * a) +
        F a ^ m * exp (b ^ 2 / 2 - t ^ 2 / 2) * exp ((b - t) * y)) ∂nu := by
    refine integral_mono (shift_integrable _ _)
      (((pow_integrable _).mul_const _).add ((exp_integrable _).const_mul _)) fun y => ?_
    have hF := pow_nonneg (F_nonneg y) (m+1)
    have hFa := pow_nonneg (F_nonneg a) m
    have h1 := mul_nonneg hF (exp_pos (-t * a)).le
    have h2 := mul_nonneg (mul_nonneg hFa (exp_pos (b ^ 2 / 2 - t ^ 2 / 2)).le)
      (exp_pos ((b - t) * y)).le
    simp only
    rcases le_total a y with h | h
    · have : F y ^ (m+1) * exp (-t * y - t ^ 2 / 2) ≤ F y ^ (m+1) * exp (-t * a) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h ht])) hF
      linarith
    · have h3 : F y ^ (m+1) ≤ F a ^ m * exp (b ^ 2 / 2 + b * y) := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (F_nonneg y) (F_mono h) m) (chernoff b y hb)
          (F_nonneg y) hFa
      have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-t * y - t ^ 2 / 2)).le
      have h5 : F a ^ m * exp (b ^ 2 / 2 + b * y) * exp (-t * y - t ^ 2 / 2) =
          F a ^ m * exp (b ^ 2 / 2 - t ^ 2 / 2) * exp ((b - t) * y) := by
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
      linarith
  rw [integral_add ((pow_integrable _).mul_const _) ((exp_integrable _).const_mul _),
    integral_mul_const, integral_const_mul, exp_int] at key
  have hm := mass (m+1)
  push_cast at hm
  have h6 : exp (b ^ 2 / 2 - t ^ 2 / 2) * exp ((b - t) ^ 2 / 2) = exp (b ^ 2 - b * t) := by
    rw [← exp_add]; congr 1; ring
  have h7 := mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (m:ℝ) + 2)
  refine h7.trans (le_of_eq ?_)
  rw [mul_assoc (F a ^ m), h6, mul_add, ← mul_assoc]
  have : ((m:ℝ) + 2) * ∫ y, F y ^ (m+1) ∂nu = 1 := by rw [← hm]; ring
  rw [this, one_mul]

lemma S_lower (m : ℕ) (t a : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    exp (-t * a - t ^ 2 / 2) * (1 - ((m:ℝ) + 2) * exp (-a ^ 2 / 2)) ≤ S m t := by
  rw [S_shift]
  have key : ∫ y, exp (-t * a - t ^ 2 / 2) * (F y ^ (m+1) - exp (-a ^ 2) * exp (a * y)) ∂nu ≤
      ∫ y, F y ^ (m+1) * exp (-t * y - t ^ 2 / 2) ∂nu := by
    refine integral_mono (((pow_integrable _).sub ((exp_integrable _).const_mul _)).const_mul _)
      (shift_integrable _ _) fun y => ?_
    have hF := pow_nonneg (F_nonneg y) (m+1)
    have hF1 : F y ^ (m+1) ≤ 1 := pow_le_one₀ (F_nonneg y) (F_le_one y)
    have he := exp_pos (-t * a - t ^ 2 / 2)
    simp only
    rcases le_total y a with h | h
    · have h1 : exp (-t * a - t ^ 2 / 2) ≤ exp (-t * y - t ^ 2 / 2) :=
        exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h ht])
      have h2 := mul_le_mul_of_nonneg_left h1 hF
      have h3 : 0 ≤ exp (-t * a - t ^ 2 / 2) * (exp (-a ^ 2) * exp (a * y)) := by positivity
      nlinarith
    · have h1 : 1 ≤ exp (-a ^ 2) * exp (a * y) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h ha])
      have h2 : exp (-t * a - t ^ 2 / 2) * (F y ^ (m+1) - exp (-a ^ 2) * exp (a * y)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
      exact h2.trans (mul_nonneg hF (exp_pos _).le)
  rw [integral_const_mul, integral_sub (pow_integrable _) ((exp_integrable _).const_mul _),
    integral_const_mul, exp_int, ← exp_add] at key
  have hm := mass (m+1)
  push_cast at hm
  have h6 : -a ^ 2 + a ^ 2 / 2 = -a ^ 2 / 2 := by ring
  rw [h6] at key
  have h7 := mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (m:ℝ) + 2)
  refine le_trans (le_of_eq ?_) h7
  have : ((m:ℝ) + 2) * ∫ y, F y ^ (m+1) ∂nu = 1 := by rw [← hm]; ring
  linear_combination (-exp (-t * a - t ^ 2 / 2)) * this

/-- lower bound for the normal tail -/
lemma F_tail (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    F a ≤ 1 - h * ((√(2 * π))⁻¹ * exp (-(a + h) ^ 2 / 2)) := by
  have h1 : h * ((√(2 * π))⁻¹ * exp (-(a + h) ^ 2 / 2)) ≤ F (a + h) - F a := by
    rw [F_sub]
    have : h * ((√(2 * π))⁻¹ * exp (-(a + h) ^ 2 / 2)) =
        ∫ _ in a..(a+h), ((√(2 * π))⁻¹ * exp (-(a + h) ^ 2 / 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    rw [this]
    refine intervalIntegral.integral_mono_on (by linarith) (by simp)
      (pdf_cont.intervalIntegrable _ _) fun x hx => ?_
    rw [pdf_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    nlinarith [hx.1, hx.2]
  linarith [F_le_one (a + h)]

lemma F_pow_le (m : ℕ) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    F a ^ m ≤ exp (-(m * (h * ((√(2 * π))⁻¹ * exp (-(a + h) ^ 2 / 2))))) := by
  have h1 := F_tail a h ha hh
  have h2 := h1.trans (one_sub_le_exp_neg _)
  refine (pow_le_pow_left₀ (F_nonneg a) h2 m).trans (le_of_eq ?_)
  rw [← exp_nat_mul]; congr 1; ring

lemma key_F (m : ℕ) (hm : 2 ≤ m) (L : ℝ) (hL : L = log ((m:ℝ) + 2)) (h21 : 21 ≤ L)
    (hd : 4 * (log L / L) ≤ 1 / 2) :
    F ((1 - 4 * (log L / L)) * √(2 * L)) ^ m ≤ exp (-(4 * L)) := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 ≤ log L := log_nonneg (by linarith)
  set d := 4 * (log L / L) with hddef
  have hd0 : 0 ≤ d := by positivity
  have hdL : d * L = 4 * log L := by rw [hddef]; field_simp
  set b := √(2 * L) with hb
  have hb2 : b ^ 2 = 2 * L := sq_sqrt (by linarith)
  have hb1 : 1 ≤ b := by rw [hb]; exact one_le_sqrt.2 (by linarith)
  have hb0 : 0 < b := by linarith
  have hbL : b ≤ 2 * L := by nlinarith
  refine (F_pow_le m _ (1 / b) (mul_nonneg (by linarith) hb0.le) (by positivity)).trans
    (exp_le_exp.2 (neg_le_neg ?_))
  have e1 : ((1 - d) * b + 1 / b) ^ 2 / 2 ≤ L - 4 * log L + 2 := by
    have : ((1 - d) * b + 1 / b) ^ 2 = (1 - d) ^ 2 * b ^ 2 + 2 * (1 - d) + 1 / b ^ 2 := by
      field_simp; ring
    rw [this, hb2, ← hdL]
    have h1 : 1 / (2 * L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [mul_nonneg (mul_nonneg hd0 (by linarith : 0 ≤ 1 - d)) hL0.le]
  have hN : exp L = (m:ℝ) + 2 := by rw [hL, exp_log (by positivity)]
  have e2 : L ^ 4 / (((m:ℝ) + 2) * 9) ≤ exp (-((1 - d) * b + 1 / b) ^ 2 / 2) := by
    have h1 : exp (-L + 4 * log L - 2) ≤ exp (-((1 - d) * b + 1 / b) ^ 2 / 2) :=
      exp_le_exp.2 (by linarith)
    refine le_trans ?_ h1
    have h2 : exp (4 * log L) = L ^ 4 := by
      rw [show 4 * log L = ((4:ℕ):ℝ) * log L by norm_num, exp_nat_mul, exp_log hL0]
    have h3 : exp (2:ℝ) ≤ 9 := by
      have : exp (2:ℝ) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      rw [this]; nlinarith [exp_one_lt_d9, exp_pos 1]
    rw [show -L + 4 * log L - 2 = 4 * log L - (L + 2) by ring, exp_sub, h2, exp_add, hN]
    gcongr
  have e3 : (1:ℝ) / 3 ≤ (√(2 * π))⁻¹ := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [sqrt_le_left (by norm_num)]; nlinarith [pi_lt_d2]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have e4 : (m:ℝ) * (1 / (2 * L) * (1 / 3 * (L ^ 4 / (((m:ℝ) + 2) * 9)))) ≤
      m * (1 / b * ((√(2 * π))⁻¹ * exp (-((1 - d) * b + 1 / b) ^ 2 / 2))) := by
    gcongr
  refine le_trans ?_ e4
  have e5 : (m:ℝ) * (1 / (2 * L) * (1 / 3 * (L ^ 4 / (((m:ℝ) + 2) * 9)))) =
      (m / (m + 2)) * (L ^ 3 / 54) := by field_simp; ring
  rw [e5]
  have e6 : (1:ℝ) / 2 ≤ m / (m + 2) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have e7 : 8 * L ≤ L ^ 3 / 54 := by nlinarith [mul_nonneg hL0.le (by nlinarith : 0 ≤ L ^ 2 - 432)]
  nlinarith

lemma u_bounds (u : ℝ) (hu : 0 ≤ u) :
    u * exp (-u / 2) ≤ 4 * exp (-u / 4) ∧
    (4 * u + u ^ 2 / 4 + 1) * exp (-u) ≤ 21 * exp (-u / 4) := by
  have h1 : u ≤ 4 * exp (u / 4) := by linarith [add_one_le_exp (u / 4)]
  have hz : 1 ≤ exp (u / 4) := one_le_exp (by linarith)
  have e1 : exp (-u / 2) = exp (-u / 4) * exp (-u / 4) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (u / 4) * exp (-u / 4) = 1 := by rw [← exp_add]; simp; ring
  have hw := exp_pos (-u / 4)
  have hw1 : exp (-u / 4) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e3 : exp (-u) = exp (-u / 2) * exp (-u / 2) := by rw [← exp_add]; congr 1; ring
  constructor
  · rw [e1]
    have := mul_le_mul_of_nonneg_right h1 (mul_pos hw hw).le
    calc _ ≤ _ := this
      _ = 4 * (exp (u / 4) * exp (-u / 4)) * exp (-u / 4) := by ring
      _ = _ := by rw [e2]; ring
  · have h2 : 4 * u + u ^ 2 / 4 + 1 ≤ 21 * exp (u / 4) ^ 2 := by nlinarith
    calc _ ≤ 21 * exp (u / 4) ^ 2 * exp (-u) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = 21 * (exp (u / 4) * exp (-u / 4)) ^ 2 * (exp (-u / 4) * exp (-u / 4)) := by
        rw [e3, e1]; ring
      _ ≤ _ := by rw [e2]; nlinarith

lemma q3_aux (u e : ℝ) (hu : 0 ≤ u) (he0 : 0 ≤ e) (hd : 4 * e ≤ 1 / 2) :
    exp (-u + 4 * e * u) - exp (-u) ≤ 4 * e * (u * exp (-u / 2)) := by
  have r1 := one_sub_le_exp_neg (4 * e * u)
  have r2 : exp (-u + 4 * e * u) * exp (-(4 * e * u)) = exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have r3 : exp (-u + 4 * e * u) ≤ exp (-u / 2) :=
    exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hd hu])
  have r4 := mul_le_mul_of_nonneg_left r1 (exp_pos (-u + 4 * e * u)).le
  have r5 := mul_le_mul_of_nonneg_right r3 (by positivity : 0 ≤ 4 * e * u)
  linarith

lemma master (m : ℕ) (hm : 2 ≤ m) (L : ℝ) (hL : L = log ((m:ℝ) + 2)) (h21 : 21 ≤ L)
    (hl : 1 ≤ log L) (hd : 4 * (log L / L) ≤ 1 / 2) (u : ℝ) (hu : 0 ≤ u) :
    |S m (u / √(2 * L)) - exp (-u)| ≤ 21 * (log L / L) * exp (-u / 4) := by
  have hF := key_F m hm L hL h21 hd
  have hL0 : 0 < L := by linarith
  set e := log L / L with he
  have he0 : 0 ≤ e := by positivity
  have heL : e * L = log L := by rw [he]; field_simp
  have h1L : 1 / L ≤ e := by rw [he]; gcongr
  set b := √(2 * L) with hb
  have hb2 : b ^ 2 = 2 * L := sq_sqrt (by linarith)
  have hb0 : 0 < b := by rw [hb]; positivity
  have hN : (m:ℝ) + 2 = exp L := by rw [hL, exp_log (by positivity)]
  obtain ⟨hu1, hu2⟩ := u_bounds u hu
  have ht : 0 ≤ u / b := by positivity
  have hw := exp_pos (-u / 4)
  have huu : exp (-u) ≤ exp (-u / 4) := exp_le_exp.2 (by linarith)
  have hU := S_upper m (u / b) ((1 - 4 * e) * b) b ht hb0.le
  have hD := S_lower m (u / b) ((1 + 4 * e) * b) ht (by positivity)
  have a1 : -(u / b) * ((1 - 4 * e) * b) = -u + 4 * e * u := by field_simp; ring
  have a2 : b ^ 2 - b * (u / b) = 2 * L - u := by rw [hb2]; field_simp
  have a3 : -(u / b) * ((1 + 4 * e) * b) - (u / b) ^ 2 / 2 = -u + -(4 * e * u + u ^ 2 / (4 * L)) := by
    rw [div_pow, hb2]; field_simp; ring
  have a4 : -((1 + 4 * e) * b) ^ 2 / 2 = -((1 + 4 * e) ^ 2 * L) := by rw [mul_pow, hb2]; ring
  rw [a1, a2, hN] at hU
  rw [a3, a4, hN, ← exp_add] at hD
  rw [abs_le]
  constructor
  · have p1 : exp (L + -((1 + 4 * e) ^ 2 * L)) ≤ e := by
      refine le_trans ?_ h1L
      rw [one_div, ← exp_log (inv_pos.2 hL0), log_inv]
      refine exp_le_exp.2 ?_
      have : (1 + 4 * e) ^ 2 * L = L + 8 * log L + 16 * e * log L := by rw [← heL]; ring
      linarith [mul_nonneg he0 (by linarith : 0 ≤ log L)]
    have p2 : 1 - e * (4 * u + u ^ 2 / 4) ≤ exp (-(4 * e * u + u ^ 2 / (4 * L))) := by
      have : u ^ 2 / (4 * L) ≤ e * (u ^ 2 / 4) := by
        calc u ^ 2 / (4 * L) = 1 / L * (u ^ 2 / 4) := by field_simp
          _ ≤ _ := by gcongr
      linarith [one_sub_le_exp_neg (4 * e * u + u ^ 2 / (4 * L))]
    have p3 : exp (-(4 * e * u + u ^ 2 / (4 * L))) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ 4 * e * u + u ^ 2 / (4 * L) := by positivity
      linarith)
    rw [exp_add (-u)] at hD
    set E := exp (-(4 * e * u + u ^ 2 / (4 * L)))
    set p := exp (L + -((1 + 4 * e) ^ 2 * L))
    have p4 : 1 - e * (4 * u + u ^ 2 / 4 + 1) ≤ E * (1 - p) := by
      have p7 : E * p ≤ 1 * e := mul_le_mul p3 p1 (exp_pos _).le zero_le_one
      linarith
    have p5 := mul_le_mul_of_nonneg_left p4 (exp_pos (-u)).le
    have p6 := mul_le_mul_of_nonneg_left hu2 he0
    linarith
  · have q1 : exp L * (F ((1 - 4 * e) * b) ^ m * exp (2 * L - u)) ≤ e * exp (-u) := by
      have : exp L * (exp (-(4 * L)) * exp (2 * L - u)) = exp (-L) * exp (-u) := by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      have q2 : exp (-L) ≤ e := by
        refine le_trans ?_ h1L
        rw [exp_neg, one_div]
        exact inv_anti₀ hL0 (by linarith [add_one_le_exp L])
      calc _ ≤ exp L * (exp (-(4 * L)) * exp (2 * L - u)) := by gcongr
        _ = _ := this
        _ ≤ _ := by gcongr
    have q3 := q3_aux u e hu he0 (by linarith)
    have q4 := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ 4 * e)
    have q5 := mul_le_mul_of_nonneg_left huu he0
    linarith [mul_nonneg he0 hw.le]

lemma moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω) (c : ℝ)
    (hc : ∀ u, 0 ≤ u → |P.real {ω | u < Y ω} - exp (-u)| ≤ c * exp (-u / 4)) (k : ℕ) :
    |(∫ ω, Y ω ^ k ∂P) - k.factorial| ≤ c * (k.factorial * 4 ^ k) := by
  have hc0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (hc 0 le_rfl)
    simpa using this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hc0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hT : Measurable fun t => P {ω | t < Y ω} :=
    (show Antitone fun t => P {ω | t < Y ω} from
      fun s t hst => measure_mono fun ω (hω : t < Y ω) => lt_of_le_of_lt hst hω).measurable
  have hmom : ∫ ω, Y ω ^ k ∂P = k * ∫ t in Ioi (0:ℝ), P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) := by
    have h := lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all _ h0) hY.aemeasurable hk'
    have h2 : ∫ ω, Y ω ^ k ∂P = ∫ ω, Y ω ^ (k:ℝ) ∂P := by simp only [rpow_natCast]
    rw [h2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => rpow_nonneg (h0 ω) _)
      (hY.pow_const _).aestronglyMeasurable, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk'.le]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      exact mul_nonneg measureReal_nonneg (rpow_nonneg (le_of_lt ht) _)
    · exact (hT.ennreal_toReal.mul (measurable_id.pow_const _)).aestronglyMeasurable
  have hg : ∀ r : ℝ, 0 < r →
      ∫ t in Ioi (0:ℝ), t ^ ((k:ℝ) - 1) * exp (-(r * t)) = (1 / r) ^ k * (k-1).factorial := by
    intro r hr
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk' hr, rpow_natCast]
    congr 1
    have := Real.Gamma_nat_eq_factorial (k-1)
    rwa [← Nat.cast_add_one, Nat.sub_add_cancel hk] at this
  have hgi : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun t : ℝ => t ^ ((k:ℝ) - 1) * exp (-(r * t))) (Ioi 0) := by
    intro r hr
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k:ℝ) - 1) (b := r)
      (by linarith) one_pos hr
    simpa [neg_mul] using this
  have hfac : (k:ℝ) * (k-1).factorial = k.factorial := by
    exact_mod_cast Nat.mul_factorial_pred hk.ne'
  have hdiffi : IntegrableOn (fun t : ℝ =>
      P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) - t ^ ((k:ℝ) - 1) * exp (-(1 * t))) (Ioi 0) := by
    refine Integrable.mono' ((hgi (1/4) (by norm_num)).const_mul c)
      ((hT.ennreal_toReal.mul (measurable_id.pow_const _)).sub
        ((measurable_id.pow_const _).mul (by fun_prop))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    have hp := rpow_nonneg ht0 ((k:ℝ) - 1)
    have := mul_le_mul_of_nonneg_right (hc t ht0) hp
    rw [show P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) - t ^ ((k:ℝ) - 1) * exp (-(1 * t)) =
      (P.real {ω | t < Y ω} - exp (-t)) * t ^ ((k:ℝ) - 1) by rw [one_mul]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    refine this.trans (le_of_eq ?_)
    rw [show -t / 4 = -(1 / 4 * t) by ring]; ring
  have hTi : IntegrableOn (fun t : ℝ => P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1)) (Ioi 0) := by
    refine (hdiffi.add (hgi 1 one_pos)).congr (ae_of_all _ fun t => ?_)
    simp
  have hsub : (∫ ω, Y ω ^ k ∂P) - k.factorial = k * ∫ t in Ioi (0:ℝ),
      (P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) - t ^ ((k:ℝ) - 1) * exp (-(1 * t))) := by
    rw [integral_sub hTi (hgi 1 one_pos), hg 1 one_pos, hmom, ← hfac]; simp; ring
  rw [hsub, abs_mul, abs_of_pos hk']
  have hb : ‖∫ t in Ioi (0:ℝ),
      (P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) - t ^ ((k:ℝ) - 1) * exp (-(1 * t)))‖ ≤
      ∫ t in Ioi (0:ℝ), c * (t ^ ((k:ℝ) - 1) * exp (-(1 / 4 * t))) := by
    refine norm_integral_le_of_norm_le ((hgi (1/4) (by norm_num)).const_mul c)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    have hp := rpow_nonneg ht0 ((k:ℝ) - 1)
    have := mul_le_mul_of_nonneg_right (hc t ht0) hp
    rw [show P.real {ω | t < Y ω} * t ^ ((k:ℝ) - 1) - t ^ ((k:ℝ) - 1) * exp (-(1 * t)) =
      (P.real {ω | t < Y ω} - exp (-t)) * t ^ ((k:ℝ) - 1) by rw [one_mul]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    refine this.trans (le_of_eq ?_)
    rw [show -t / 4 = -(1 / 4 * t) by ring]; ring
  rw [integral_const_mul, hg (1/4) (by norm_num), Real.norm_eq_abs] at hb
  refine (mul_le_mul_of_nonneg_left hb hk'.le).trans (le_of_eq ?_)
  rw [← hfac]; norm_num; ring

lemma sort_le {n : ℕ} (x : Fin n → ℝ) {r s : Fin n} (h : r ≤ s) :
    orderStat x r ≤ orderStat x s := Tuple.monotone_sort x h

lemma qr_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ quasiRange x := by
  unfold quasiRange
  split_ifs with h
  · exact sub_nonneg.2 (sort_le x (by simp only [Fin.mk_le_mk]; omega))
  · exact le_rfl

lemma lt_qr_iff (m : ℕ) (x : Fin (m+2) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t < quasiRange x ↔ ∃ i, ∀ j, j ≠ i → x j < x i - t := by
  have hq : quasiRange x = orderStat x ⟨m+1, by omega⟩ - orderStat x ⟨m, by omega⟩ := by
    unfold quasiRange
    rw [dif_pos (by omega)]; rfl
  rw [hq]
  constructor
  · intro h
    refine ⟨Tuple.sort x ⟨m+1, by omega⟩, fun j hj => ?_⟩
    obtain ⟨r, rfl⟩ := (Tuple.sort x).surjective j
    have hr : r ≤ ⟨m, by omega⟩ := by
      have : r ≠ ⟨m+1, by omega⟩ := fun h => hj (by rw [h])
      rw [Fin.le_def]; have h2 := r.2
      have : r.1 ≠ m + 1 := fun h => this (Fin.ext h)
      simp only; omega
    have := sort_le x hr
    unfold orderStat at *
    linarith
  · rintro ⟨i, hi⟩
    obtain ⟨r, rfl⟩ := (Tuple.sort x).surjective i
    have hr : r = ⟨m+1, by omega⟩ := by
      by_contra hne
      have h1 := hi (Tuple.sort x ⟨m+1, by omega⟩) (fun h => hne ((Tuple.sort x).injective h).symm)
      have h2 : orderStat x r ≤ orderStat x ⟨m+1, by omega⟩ :=
        sort_le x (by rw [Fin.le_def]; have := r.2; simp only; omega)
      unfold orderStat at h2
      linarith
    subst hr
    have h1 := hi (Tuple.sort x ⟨m, by omega⟩) (fun h => by
      have := congrArg Fin.val ((Tuple.sort x).injective h)
      simp at this)
    unfold orderStat
    linarith

/-- law of a sample of size `n` -/
noncomputable abbrev Pi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => nu

lemma ev_meas (m : ℕ) (t : ℝ) (i : Fin (m+2)) :
    MeasurableSet {x : Fin (m+2) → ℝ | ∀ j, j ≠ i → x j < x i - t} := by
  have : {x : Fin (m+2) → ℝ | ∀ j, j ≠ i → x j < x i - t} =
      ⋂ j, ⋂ (_ : j ≠ i), {x | x j < x i - t} := by ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) ((measurable_pi_apply i).sub measurable_const)

lemma lt_qr_set (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : {x : Fin (m+2) → ℝ | t < quasiRange x} =
    ⋃ i, {x : Fin (m+2) → ℝ | ∀ j, j ≠ i → x j < x i - t} := by
  ext x; simpa using lt_qr_iff m x t ht

lemma qr_meas (n : ℕ) : Measurable (quasiRange : (Fin n → ℝ) → ℝ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : (quasiRange : (Fin n → ℝ) → ℝ) = fun _ => 0 := by
      funext x; unfold quasiRange; rw [dif_neg (by omega)]
    rw [this]; exact measurable_const
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    refine measurable_of_Ioi fun t => ?_
    rcases le_or_gt 0 t with ht | ht
    · change MeasurableSet {x : Fin (m+2) → ℝ | t < quasiRange x}
      rw [lt_qr_set m t ht]
      exact MeasurableSet.iUnion fun i => ev_meas m t i
    · have : (quasiRange : (Fin (m+2) → ℝ) → ℝ) ⁻¹' Ioi t = univ :=
        eq_univ_of_forall fun x => lt_of_lt_of_le ht (qr_nonneg x)
      rw [this]; exact MeasurableSet.univ

lemma ev_prob (m : ℕ) (t : ℝ) (i : Fin (m+2)) :
    (Pi (m+2)).real {x | ∀ j, j ≠ i → x j < x i - t} = ∫ z, F (z - t) ^ (m+1) ∂nu := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+2) => nu) i
  have hs : MeasurableSet {p : ℝ × (Fin (m+1) → ℝ) | ∀ j, p.2 j < p.1 - t} := by
    have : {p : ℝ × (Fin (m+1) → ℝ) | ∀ j, p.2 j < p.1 - t} = ⋂ j, {p | p.2 j < p.1 - t} := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) (measurable_fst.sub_const t)
  have he : {x : Fin (m+2) → ℝ | ∀ j, j ≠ i → x j < x i - t} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => ℝ) i) ⁻¹'
        {p : ℝ × (Fin (m+1) → ℝ) | ∀ j, p.2 j < p.1 - t} := by
    ext x
    constructor
    · intro h j
      exact h _ (Fin.succAbove_ne i j)
    · intro h j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h k
  rw [he, measureReal_def, hmp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply hs]
  have hfib : ∀ z : ℝ, (Measure.pi fun _ : Fin (m+1) => nu)
      (Prod.mk z ⁻¹' {p : ℝ × (Fin (m+1) → ℝ) | ∀ j, p.2 j < p.1 - t}) =
      ENNReal.ofReal (F (z - t) ^ (m+1)) := by
    intro z
    have : Prod.mk z ⁻¹' {p : ℝ × (Fin (m+1) → ℝ) | ∀ j, p.2 j < p.1 - t} =
        Set.pi univ fun _ => Iio (z - t) := by ext y; simp
    rw [this, Measure.pi_pi]
    have h1 : nu (Iio (z - t)) = ENNReal.ofReal (F (z - t)) := by
      have : NullSingletonClass nu := nullSingletonClass_gaussianReal one_ne_zero
      rw [measure_congr Iio_ae_eq_Iic]
      exact (ofReal_cdf nu (z - t)).symm
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (F_nonneg _)]
  have hFm : Measurable fun z => F (z - t) ^ (m+1) :=
    (F_meas.comp (measurable_id.sub_const t)).pow_const _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => pow_nonneg (F_nonneg _) _)
    hFm.aestronglyMeasurable]
  congr 1
  exact lintegral_congr hfib

lemma tail_eq (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (Pi (m+2)).real {x | t < quasiRange x} = S m t := by
  rw [lt_qr_set m t ht, measureReal_iUnion_fintype ?_ (ev_meas m t)]
  · simp only [ev_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold S; push_cast; ring
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h1 := hx j hij.symm
    have h2 := hy i hij
    linarith

lemma qr_pow_int (n k : ℕ) : Integrable (fun x => quasiRange x ^ k) (Pi n) := by
  have hc : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) k (Pi n) := fun i =>
    (memLp_id_gaussianReal' (k : ENNReal) (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => nu) i)
  have hs : MemLp (fun x : Fin n → ℝ => ∑ i, 2 * |x i|) k (Pi n) :=
    memLp_finsetSum _ fun i _ => ((hc i).abs).const_mul 2
  have hq : MemLp (quasiRange : (Fin n → ℝ) → ℝ) k (Pi n) := by
    refine hs.mono (qr_meas n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hsum : ∀ i : Fin n, |x i| ≤ ∑ j, |x j| := fun i =>
      Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h0 : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [← Finset.mul_sum, Real.norm_of_nonneg (qr_nonneg x), Real.norm_of_nonneg (by positivity)]
    unfold quasiRange
    split_ifs with h
    · unfold orderStat
      have h1 := hsum (Tuple.sort x ⟨n - 1, by omega⟩)
      have h2 := hsum (Tuple.sort x ⟨n - 2, by omega⟩)
      linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, le_abs_self (x (Tuple.sort x ⟨n - 1, by omega⟩)),
        neg_abs_le (x (Tuple.sort x ⟨n - 2, by omega⟩))]
    · positivity
  refine (hq.integrable_norm_pow').congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_of_nonneg (qr_nonneg x)]

/-- scale -/
noncomputable def B (n : ℕ) : ℝ := √(2 * log n)
/-- relative error -/
noncomputable def ep (n : ℕ) : ℝ := log (log n) / log n

lemma tail_bound : ∀ᶠ n : ℕ in atTop, 0 < B n ∧ 0 < log n ∧ 0 ≤ ep n ∧ ep n ≤ 1 ∧
    ∀ u, 0 ≤ u → |(Pi n).real {x | u < B n * quasiRange x} - exp (-u)| ≤
      21 * ep n * exp (-u / 4) := by
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun L : ℝ => log L / L) atTop (nhds 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop 21,
    (tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
    (hr.comp hlog).eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with n hn h21 hl hd
  simp only [Function.comp] at hl hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hL : log ((m + 2 : ℕ) : ℝ) = log ((m:ℝ) + 2) := by push_cast; rfl
  have hL0 : 0 < log ((m + 2 : ℕ) : ℝ) := by linarith
  have hB : 0 < B (m+2) := by unfold B; positivity
  refine ⟨hB, hL0, by unfold ep; positivity, by unfold ep; linarith, fun u hu => ?_⟩
  have hset : {x : Fin (m+2) → ℝ | u < B (m+2) * quasiRange x} =
      {x | u / B (m+2) < quasiRange x} := by
    ext x; simp only [mem_ofPred_eq]; rw [div_lt_iff₀ hB, mul_comm]
  rw [hset, tail_eq m _ (by positivity)]
  exact master m (by omega) _ hL h21 hl (by linarith) u hu

/-- moments with error term, for the product measure -/
lemma pi_moment (k : ℕ) :
    (fun n => (∫ x, quasiRange x ^ k ∂(Pi n)) - (k.factorial : ℝ) / B n ^ k)
      =O[atTop] fun n => ep n / B n ^ k := by
  refine IsBigO.of_bound (21 * (k.factorial * 4 ^ k)) ?_
  filter_upwards [tail_bound] with n ⟨hB, _, he, _, h⟩
  have hm := moment (Pi n) (fun x => B n * quasiRange x) ((qr_meas n).const_mul _)
    (fun x => mul_nonneg hB.le (qr_nonneg x)) _ h k
  simp only [mul_pow] at hm
  rw [integral_const_mul] at hm
  have hBk : 0 < B n ^ k := pow_pos hB k
  have e : (∫ x, quasiRange x ^ k ∂(Pi n)) - (k.factorial : ℝ) / B n ^ k =
      (B n ^ k * (∫ x, quasiRange x ^ k ∂(Pi n)) - k.factorial) / B n ^ k := by
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hBk, Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc]
  gcongr
  linarith

lemma ep_lim : Tendsto ep atTop (nhds 0) := by
  have hr : Tendsto (fun L : ℝ => log L / L) atTop (nhds 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact hr.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma B_sq (n : ℕ) (h : 0 < log (n:ℝ)) : B n ^ 2 = 2 * log n := sq_sqrt (by linarith)

theorem all (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hI : iIndepFun X P) :
    let G : ℕ → Ω → ℝ := fun n ω => quasiRange (fun i : Fin n => X i ω)
    (∀ n k : ℕ, Integrable (fun ω => G n ω ^ k) P) ∧
    ((fun n => (∫ ω, G n ω ∂P) - 1 / B n) =O[atTop] fun n => ep n / B n) ∧
    ((fun n => (∫ ω, G n ω ^ 2 ∂P) - 1 / Real.log n) =O[atTop] fun n => ep n / Real.log n) ∧
    ((fun n => Var[G n; P] - 1 / (2 * Real.log n)) =O[atTop] fun n => ep n / Real.log n) ∧
    (∀ k : ℕ, (fun n => (∫ ω, G n ω ^ k ∂P) - (k.factorial : ℝ) / B n ^ k)
      =O[atTop] fun n => ep n / B n ^ k) ∧
    (∀ k : ℕ, (fun n => ∫ ω, G n ω ^ k ∂P) ~[atTop] fun n => (k.factorial : ℝ) / B n ^ k) ∧
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ u : ℝ, 0 ≤ u →
      |P.real {ω | B n * G n ω ≤ u} - (1 - Real.exp (-u))| ≤ C * ep n) := by
  intro G
  have hP : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
  have hae : ∀ n : ℕ, AEMeasurable (fun ω (i : Fin n) => X i ω) P := fun n =>
    aemeasurable_pi_lambda _ fun i => (hX i).aemeasurable
  have hlaw : ∀ n : ℕ, Measure.map (fun ω (i : Fin n) => X i ω) P = Pi n := by
    intro n
    have h1 : iIndepFun (fun i : Fin n => X i) P := hI.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hX i).aemeasurable).1 h1]
    congr 1; funext i; exact (hX i).map_eq
  have hint : ∀ n k : ℕ, Integrable (fun ω => G n ω ^ k) P := by
    intro n k
    have := qr_pow_int n k
    rw [← hlaw n] at this
    exact this.comp_aemeasurable (hae n)
  have hE : ∀ n k : ℕ, ∫ ω, G n ω ^ k ∂P = ∫ x, quasiRange x ^ k ∂(Pi n) := by
    intro n k
    rw [← hlaw n, integral_map (hae n) ((qr_meas n).pow_const k).aestronglyMeasurable]
  have hO : ∀ k : ℕ, (fun n => (∫ ω, G n ω ^ k ∂P) - (k.factorial : ℝ) / B n ^ k)
      =O[atTop] fun n => ep n / B n ^ k := by
    intro k; simp only [hE]; exact pi_moment k
  have h1 : (fun n => (∫ ω, G n ω ∂P) - 1 / B n) =O[atTop] fun n => ep n / B n := by
    simpa using hO 1
  have hlogpos : ∀ᶠ n : ℕ in atTop, 0 < B n ∧ 0 < log (n:ℝ) ∧ 0 ≤ ep n ∧ ep n ≤ 1 :=
    tail_bound.mono fun _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩
  have h2 : (fun n => (∫ ω, G n ω ^ 2 ∂P) - 1 / Real.log n) =O[atTop]
      fun n => ep n / Real.log n := by
    have e1 : (fun n : ℕ => (∫ ω, G n ω ^ 2 ∂P) - ((2:ℕ).factorial : ℝ) / B n ^ 2) =ᶠ[atTop]
        fun n => (∫ ω, G n ω ^ 2 ∂P) - 1 / Real.log n := by
      filter_upwards [hlogpos] with n ⟨_, hl, _⟩
      rw [B_sq n hl]; simp; field_simp
    refine ((hO 2).congr' e1 EventuallyEq.rfl).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hlogpos] with n ⟨_, hl, he, _⟩
    rw [B_sq n hl, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    gcongr; linarith
  refine ⟨hint, h1, h2, ?_, hO, ?_, 21, ?_⟩
  · have hv : ∀ n, Var[G n; P] = (∫ ω, G n ω ^ 2 ∂P) - (∫ ω, G n ω ∂P) ^ 2 := by
      intro n
      have hm : AEStronglyMeasurable (G n) P :=
        ((qr_meas n).comp_aemeasurable (hae n)).aestronglyMeasurable
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm).2 (hint n 2))]
      rfl
    obtain ⟨c1, hc1⟩ := h1.bound
    obtain ⟨c2, hc2⟩ := h2.bound
    refine IsBigO.of_bound (c2 + |c1| + c1 ^ 2) ?_
    filter_upwards [hlogpos, hc1, hc2] with n ⟨hB, hl, he, he1⟩ b1 b2
    have hB2 := B_sq n hl
    rw [hv]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ep n / B n)] at b1
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ep n / log n)] at b2 ⊢
    set a := ∫ ω, G n ω ∂P
    set s := ∫ ω, G n ω ^ 2 ∂P
    have key : s - a ^ 2 - 1 / (2 * log n) =
        (s - 1 / log n) - 2 * (a - 1 / B n) * (1 / B n) - (a - 1 / B n) ^ 2 := by
      have : (1 / B n) ^ 2 = 1 / (2 * log n) := by rw [div_pow, hB2]; simp
      have h3 : 1 / log n = 2 * (1 / (2 * log n)) := by field_simp
      rw [h3, ← this]; ring
    rw [key, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at b1 b2
    have b1' : |a - 1 / B n| ≤ |c1| * (ep n / B n) :=
      b1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have t1 : |2 * (a - 1 / B n) * (1 / B n)| ≤ |c1| * (ep n / log n) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / B n), abs_two]
      calc _ ≤ 2 * (|c1| * (ep n / B n)) * (1 / B n) := by gcongr
        _ = 2 * |c1| * ep n / B n ^ 2 := by field_simp
        _ = _ := by rw [hB2]; field_simp
    have t2 : |(a - 1 / B n) ^ 2| ≤ c1 ^ 2 * (ep n / log n) := by
      rw [abs_pow]
      calc _ ≤ (|c1| * (ep n / B n)) ^ 2 := by gcongr
        _ = c1 ^ 2 * (ep n * ep n / B n ^ 2) := by rw [mul_pow, sq_abs]; ring
        _ ≤ c1 ^ 2 * (ep n * 1 / log n) := by rw [hB2]; gcongr; linarith
        _ = _ := by rw [mul_one]
    calc _ ≤ |s - 1 / log n| + |2 * (a - 1 / B n) * (1 / B n)| + |(a - 1 / B n) ^ 2| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by linarith
  · intro k
    refine (hO k).trans_isLittleO (IsLittleO.of_bound fun c hc => ?_)
    have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
    filter_upwards [hlogpos, ep_lim.eventually_le_const hc] with n ⟨hB, hl, he, _⟩ hec
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    gcongr
    nlinarith
  · filter_upwards [tail_bound] with n ⟨hB, hl, he, _, h⟩ u hu
    have hs : MeasurableSet {x : Fin n → ℝ | B n * quasiRange x ≤ u} :=
      measurableSet_le ((qr_meas n).const_mul _) measurable_const
    have e1 : P.real {ω | B n * G n ω ≤ u} = (Pi n).real {x | B n * quasiRange x ≤ u} := by
      rw [← hlaw n, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable (hae n) hs]
      rfl
    have e2 : {x : Fin n → ℝ | u < B n * quasiRange x} = {x | B n * quasiRange x ≤ u}ᶜ := by
      ext x; simp
    have h3 := h u hu
    rw [e2, probReal_compl_eq_one_sub hs] at h3
    rw [e1, abs_sub_comm]
    have h4 : exp (-u / 4) ≤ 1 := exp_le_one_iff.2 (by linarith)
    calc _ = |1 - (Pi n).real {x | B n * quasiRange x ≤ u} - exp (-u)| := by congr 1; ring
      _ ≤ _ := h3
      _ ≤ 21 * ep n * 1 := by gcongr
      _ = _ := mul_one _

end QR439555

theorem OMA.solution : type_of% @OMA.S_mo_439555_c2.main := by
  intro Ω mΩ P X hX hI
  exact QR439555.all Ω mΩ P X hX hI

