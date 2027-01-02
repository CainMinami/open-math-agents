import OMAStatements.S_mo_344527_c2
import Mathlib

/-!
Proof of mo-344527-c2. Source of the result: V. Bentkus, On the dependence of the Berry-Esseen bound on dimension
(J. Statist. Plann. Inference 113, 2003), to which the answer https://mathoverflow.net/a/344601 points.

Route of this proof (the classical smoothing and induction method for convex sets, arranged for formalization).
1. Whitening turns the claim into a comparison of S = X_1 + ... + X_n, with covariance one, and a standard Gaussian Z
   on an intersection of half-spaces, since the ball of the operator norm is an intersection of half-spaces.
2. Gaussian anti-concentration: the shell between two parallel intersections of half-spaces at distance r has Gaussian
   measure at most 2 m √m r in dimension m (slice along coordinate directions).
3. Interpolation: differentiate the probability that cos θ S + sin θ Z lies in the set. Second order terms cancel, and
   the third order terms are bounded through the law of S without X_i, which the induction compares to a Gaussian.
4. Integrating over θ and removing the smoothing gives the recursion that closes the induction on n.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
namespace BE
abbrev E (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι
variable {ι : Type} [Fintype ι]

noncomputable def rho (z : E ι) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)

lemma rho_cont : Continuous (rho : E ι → ℝ) := by unfold rho; fun_prop

lemma rho_nonneg (z : E ι) : 0 ≤ rho z := by unfold rho; positivity

lemma integrable_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : E ι => Real.exp (-a * ‖z‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E ι) (b := (a : ℂ))
    (by simpa using ha) 0 0).norm
  refine h.congr (.of_forall fun z => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

lemma rho_integrable : Integrable (rho : E ι → ℝ) := by
  refine ((integrable_exp_neg (ι := ι) (a := 1 / 2) (by norm_num)).const_mul
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2))).congr (.of_forall fun z => ?_)
  simp only [rho]; ring_nf

lemma gamma_eq : stdGaussian (E ι) = volume.withDensity (fun z => ENNReal.ofReal (rho z)) := by
  have : IsFiniteMeasure (volume.withDensity fun z : E ι => ENNReal.ofReal (rho z)) :=
    isFiniteMeasure_withDensity_ofReal rho_integrable.2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by have := (rho_cont (ι := ι)).measurable; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E ι) (b := 1 / 2)
    (by norm_num) Complex.I t
  have h2 : ∀ z : E ι, (ENNReal.ofReal (rho z)).toReal • Complex.exp (⟪z, t⟫ * Complex.I) =
      (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2) * ‖z‖ ^ 2 + Complex.I * ⟪t, z⟫) := by
    intro z
    rw [ENNReal.toReal_ofReal (rho_nonneg z), rho, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have h3 : ((Real.pi : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (E ι) : ℂ) / 2) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp.le]
    congr 1
    · push_cast; ring
    · simp
  rw [h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hp]
  have h4 : -(Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 = 0 := by ring
  rw [h4, Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

lemma int_gamma (F : E ι → ℝ) : ∫ z, F z ∂(stdGaussian (E ι)) = ∫ z, F z * rho z := by
  rw [gamma_eq, integral_withDensity_eq_integral_toReal_smul
    (by have := (rho_cont (ι := ι)).measurable; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (rho_nonneg z), smul_eq_mul, mul_comm]

lemma integrable_gamma_iff (F : E ι → ℝ) :
    Integrable F (stdGaussian (E ι)) ↔ Integrable (fun z => F z * rho z) := by
  rw [gamma_eq, integrable_withDensity_iff
    (by have := (rho_cont (ι := ι)).measurable; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (rho_nonneg z)]

lemma rho_shift (z h : E ι) : rho (z - h) = rho z * Real.exp (⟪h, z⟫ - ‖h‖ ^ 2 / 2) := by
  unfold rho
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [@norm_sub_sq_real, real_inner_comm]; ring

/-- Cameron-Martin shift for the standard Gaussian. -/
lemma shift (F : E ι → ℝ) (h : E ι) :
    ∫ z, F (z + h) ∂(stdGaussian (E ι)) =
      ∫ z, F z * Real.exp (⟪h, z⟫ - ‖h‖ ^ 2 / 2) ∂(stdGaussian (E ι)) := by
  rw [int_gamma, int_gamma]
  have := integral_add_right_eq_self (μ := (volume : Measure (E ι)))
    (fun z => F z * rho (z - h)) h
  simp only [add_sub_cancel_right] at this
  rw [this]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [rho_shift]; ring

lemma poly_exp_le (k : ℕ) (c : ℝ) (hc : 0 ≤ c) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k * Real.exp (c * r) ≤ C * Real.exp (a * r ^ 2) := by
  refine ⟨k.factorial * Real.exp (1 + (c + 1) ^ 2 / (4 * a)), by positivity, fun r hr => ?_⟩
  have h1 : (1 + r) ^ k ≤ k.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by linarith) k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc (1 + r) ^ k * Real.exp (c * r)
      ≤ k.factorial * Real.exp (1 + r) * Real.exp (c * r) := by gcongr
    _ = k.factorial * Real.exp (1 + (c + 1) * r) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ k.factorial * Real.exp (1 + (c + 1) ^ 2 / (4 * a) + a * r ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : 0 ≤ a * (r - (c + 1) / (2 * a)) ^ 2 := by positivity
        have h2 : a * (r - (c + 1) / (2 * a)) ^ 2 = a * r ^ 2 - (c + 1) * r + (c + 1) ^ 2 / (4 * a) := by
          field_simp; ring
        linarith
    _ = _ := by rw [Real.exp_add, mul_assoc]

lemma integrable_poly_exp (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun z : E ι => (1 + ‖z‖) ^ k * Real.exp (c * ‖z‖)) (stdGaussian (E ι)) := by
  rw [integrable_gamma_iff]
  obtain ⟨C, hC, h⟩ := poly_exp_le k c hc (a := 1 / 4) (by norm_num)
  refine ((integrable_exp_neg (ι := ι) (a := 1 / 4) (by norm_num)).const_mul
    (C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2))).mono'
    (by have := rho_cont (ι := ι); fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by have := rho_nonneg z; positivity)]
  calc _ ≤ C * Real.exp (1 / 4 * ‖z‖ ^ 2) * rho z := by
        exact mul_le_mul_of_nonneg_right (h _ (norm_nonneg _)) (rho_nonneg z)
    _ = _ := by
        unfold rho
        rw [show C * Real.exp (1 / 4 * ‖z‖ ^ 2) * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / 2)) = C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (Real.exp (1 / 4 * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / 2)) by ring, ← Real.exp_add]
        ring_nf

lemma integrable_poly (k : ℕ) :
    Integrable (fun z : E ι => (1 + ‖z‖) ^ k) (stdGaussian (E ι)) := by
  simpa using integrable_poly_exp (ι := ι) k 0 le_rfl

/-- bounded times polynomially bounded is integrable -/
lemma integrable_of_poly {F : E ι → ℝ} (hF : Measurable F) (C : ℝ) (k : ℕ)
    (h : ∀ z, |F z| ≤ C * (1 + ‖z‖) ^ k) : Integrable F (stdGaussian (E ι)) :=
  ((integrable_poly k).const_mul C).mono' hF.aestronglyMeasurable (.of_forall h)

lemma deriv_gen {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {q q' : E ι → ℝ}
    (hq : Continuous q) (hq' : Continuous q') {C : ℝ}
    (hqC : ∀ z, |q z| ≤ C * (1 + ‖z‖) ^ 3) (hqC' : ∀ z, |q' z| ≤ C * (1 + ‖z‖) ^ 3) (x : E ι)
    (hd : ∀ (z : E ι) (t : ℝ), HasDerivAt (fun t : ℝ => q (z - t • x)) (-q' (z - t • x)) t)
    {s : ℝ} (hs : s ≠ 0) (u : E ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z, f (u + t • x + s • z) * q z ∂(stdGaussian (E ι)))
      (s⁻¹ * ∫ z, f (u + t₀ • x + s • z) * (q z * ⟪x, z⟫ - q' z) ∂(stdGaussian (E ι))) t₀ := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hqC 0); simpa using this
  -- derivative in the shift parameter at zero
  have main : ∀ v : E ι, HasDerivAt (fun h : ℝ => ∫ z, f (v + s • z) *
      (q (z - h • x) * Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2)) ∂(stdGaussian (E ι)))
      (∫ z, f (v + s • z) * (q z * ⟪x, z⟫ - q' z) ∂(stdGaussian (E ι))) 0 := by
    intro v
    have hfm : Measurable fun z : E ι => f (v + s • z) := hf.comp (by fun_prop)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := stdGaussian (E ι)) (s := Metric.ball (0 : ℝ) 1) (x₀ := (0 : ℝ))
      (F := fun h z => f (v + s • z) *
        (q (z - h • x) * Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2)))
      (F' := fun h z => f (v + s • z) *
        (-q' (z - h • x) * Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2) +
          q (z - h • x) * (Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2) *
            (⟪x, z⟫ - h * ‖x‖ ^ 2))))
      (bound := fun z => (2 * C * (1 + ‖x‖) ^ 5) * ((1 + ‖z‖) ^ 4 * Real.exp (‖x‖ * ‖z‖)))
      (Metric.ball_mem_nhds _ one_pos)
      (.of_forall fun h => (hfm.mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable)
      ?_ (hfm.mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable
      (.of_forall fun z h hh => ?_)
      ((integrable_poly_exp 4 ‖x‖ (norm_nonneg _)).const_mul _)
      (.of_forall fun z h hh => ?_)
    · refine key.2.congr_deriv ?_
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp; ring_nf; simp
    · refine integrable_of_poly (hfm.mul (by fun_prop : Continuous _).measurable) C 3 fun z => ?_
      simp only [zero_smul, sub_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, Real.exp_zero, mul_one, abs_mul]
      calc |f (v + s • z)| * |q z| ≤ 1 * (C * (1 + ‖z‖) ^ 3) := by
            gcongr
            · exact hf1 _
            · exact hqC z
        _ = _ := one_mul _
    · -- bound
      have hh1 : |h| ≤ 1 := by
        have := hh; simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
        exact this.le
      have e1 : Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2) ≤ Real.exp (‖x‖ * ‖z‖) := by
        apply Real.exp_le_exp.2
        have h1 : h * ⟪x, z⟫ ≤ |h| * (‖x‖ * ‖z‖) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; gcongr; exact abs_real_inner_le_norm x z
        have h2 : |h| * (‖x‖ * ‖z‖) ≤ 1 * (‖x‖ * ‖z‖) := by gcongr
        have h3 : 0 ≤ h ^ 2 * ‖x‖ ^ 2 / 2 := by positivity
        linarith
      have n1 : 1 + ‖z - h • x‖ ≤ (1 + ‖x‖) * (1 + ‖z‖) := by
        have : ‖z - h • x‖ ≤ ‖z‖ + ‖x‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          have : |h| * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
          linarith
        nlinarith [norm_nonneg x, norm_nonneg z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]
      have b1 : C * (1 + ‖z - h • x‖) ^ 3 ≤ C * ((1 + ‖x‖) * (1 + ‖z‖)) ^ 3 := by gcongr
      have i1 : |⟪x, z⟫ - h * ‖x‖ ^ 2| ≤ (1 + ‖x‖) ^ 2 * (1 + ‖z‖) - 1 := by
        have h1 := abs_real_inner_le_norm x z
        have h2 : |h * ‖x‖ ^ 2| ≤ 1 * ‖x‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2)]; gcongr
        refine (abs_sub _ _).trans ?_
        nlinarith [norm_nonneg x, norm_nonneg z, mul_nonneg (norm_nonneg x) (norm_nonneg z),
          mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg z)]
      set e := Real.exp (h * ⟪x, z⟫ - h ^ 2 * ‖x‖ ^ 2 / 2) with he
      have he0 : 0 ≤ e := (Real.exp_pos _).le
      set B := C * ((1 + ‖x‖) * (1 + ‖z‖)) ^ 3 with hB
      have hB0 : 0 ≤ B := by positivity
      have q1 : |q (z - h • x)| ≤ B := (hqC _).trans b1
      have q2 : |q' (z - h • x)| ≤ B := (hqC' _).trans b1
      rw [Real.norm_eq_abs, abs_mul]
      have t1 : |-q' (z - h • x) * e + q (z - h • x) * (e * (⟪x, z⟫ - h * ‖x‖ ^ 2))| ≤
          B * e + B * (e * ((1 + ‖x‖) ^ 2 * (1 + ‖z‖) - 1)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg he0]
        gcongr
      have t2 : B * e + B * (e * ((1 + ‖x‖) ^ 2 * (1 + ‖z‖) - 1)) =
          C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * e) := by rw [hB]; ring
      calc _ ≤ 1 * (C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * e)) := by
            gcongr
            · exact hf1 _
            · exact t1.trans t2.le
        _ ≤ 2 * C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * Real.exp (‖x‖ * ‖z‖)) := by
            have : C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * e) ≤
              C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * Real.exp (‖x‖ * ‖z‖)) := by gcongr
            have h0 : 0 ≤ C * (1 + ‖x‖) ^ 5 * ((1 + ‖z‖) ^ 4 * Real.exp (‖x‖ * ‖z‖)) := by
              positivity
            linarith
    · refine HasDerivAt.const_mul _ ((hd z h).mul ?_)
      refine HasDerivAt.exp ?_
      have h1 := (hasDerivAt_id h).mul_const ⟪x, z⟫
      have h2 := (((hasDerivAt_id h).pow 2).mul_const (‖x‖ ^ 2)).div_const 2
      refine (h1.sub h2).congr_deriv ?_
      simp
      ring
  have eq1 : ∀ t : ℝ, ∫ z, f (u + t • x + s • z) * q z ∂(stdGaussian (E ι)) =
      ∫ z, f ((u + t₀ • x) + s • z) * (q (z - ((t - t₀) / s) • x) *
        Real.exp (((t - t₀) / s) * ⟪x, z⟫ - ((t - t₀) / s) ^ 2 * ‖x‖ ^ 2 / 2))
        ∂(stdGaussian (E ι)) := by
    intro t
    have := shift (fun z => f ((u + t₀ • x) + s • z) * q (z - ((t - t₀) / s) • x))
      (((t - t₀) / s) • x)
    simp only [add_sub_cancel_right] at this
    rw [← integral_congr_ae (.of_forall fun z => ?_), this]
    · refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, RCLike.conj_to_real]
      ring
    · refine congrArg₂ (· * ·) (congrArg f ?_) rfl
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hs, sub_smul]; abel
  rw [show (fun t : ℝ => ∫ z, f (u + t • x + s • z) * q z ∂(stdGaussian (E ι))) = _ from
    funext eq1]
  have hg : HasDerivAt (fun t : ℝ => (t - t₀) / s) s⁻¹ t₀ := by
    simpa using ((hasDerivAt_id t₀).sub_const t₀).div_const s
  have hm := main (u + t₀ • x)
  rw [show (0 : ℝ) = (t₀ - t₀) / s by simp] at hm
  have := hm.comp t₀ hg
  rw [mul_comm]
  exact this

lemma integrable_poly_gauss {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun z : E ι => (1 + ‖z‖) ^ k * Real.exp (-a * ‖z‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := poly_exp_le k 0 le_rfl (a := a / 2) (by positivity)
  refine ((integrable_exp_neg (ι := ι) (a := a / 2) (by positivity)).const_mul C).mono'
    (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := h ‖z‖ (norm_nonneg _)
  rw [zero_mul, Real.exp_zero, mul_one] at h1
  calc _ ≤ C * Real.exp (a / 2 * ‖z‖ ^ 2) * Real.exp (-a * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

noncomputable def NN (c₁ s₁ : ℝ) (x z : E ι) (θ : ℝ) : ℝ :=
  (c₁ - Real.cos θ) ^ 2 * ‖x‖ ^ 2 + 2 * (c₁ - Real.cos θ) * s₁ * ⟪x, z⟫ + s₁ ^ 2 * ‖z‖ ^ 2

noncomputable def NN' (c₁ s₁ : ℝ) (x z : E ι) (θ : ℝ) : ℝ :=
  2 * (c₁ - Real.cos θ) * Real.sin θ * ‖x‖ ^ 2 + 2 * Real.sin θ * s₁ * ⟪x, z⟫

noncomputable def GG (c₁ s₁ : ℝ) (x z : E ι) (θ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp ((Fintype.card ι : ℝ) * (Real.log s₁ - Real.log (Real.sin θ)) -
      NN c₁ s₁ x z θ / (2 * Real.sin θ ^ 2))

noncomputable def LL (c₁ s₁ : ℝ) (x z : E ι) (θ : ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) * (Real.cos θ / Real.sin θ) -
    (NN' c₁ s₁ x z θ * (2 * Real.sin θ ^ 2) -
      NN c₁ s₁ x z θ * (4 * Real.sin θ * Real.cos θ)) / (2 * Real.sin θ ^ 2) ^ 2

lemma NN_deriv (c₁ s₁ : ℝ) (x z : E ι) (θ : ℝ) :
    HasDerivAt (NN c₁ s₁ x z) (NN' c₁ s₁ x z θ) θ := by
  have h1 : HasDerivAt (fun θ => c₁ - Real.cos θ) (Real.sin θ) θ := by
    simpa using (Real.hasDerivAt_cos θ).const_sub c₁
  have h2 := ((h1.pow 2).mul_const (‖x‖ ^ 2)).add (((h1.const_mul 2).mul_const s₁).mul_const ⟪x, z⟫)
  have h3 := h2.add_const (s₁ ^ 2 * ‖z‖ ^ 2)
  refine h3.congr_deriv ?_
  simp [NN']

lemma GG_deriv (c₁ s₁ : ℝ) (x z : E ι) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    HasDerivAt (GG c₁ s₁ x z) (GG c₁ s₁ x z θ * LL c₁ s₁ x z θ) θ := by
  have hs := Real.hasDerivAt_sin θ
  have h1 := (((hs.log hθ.ne').const_sub (Real.log s₁)).const_mul (Fintype.card ι : ℝ)).sub
    ((NN_deriv c₁ s₁ x z θ).div ((hs.pow 2).const_mul 2) (by simp [hθ.ne']))
  have h2 := h1.exp.const_mul ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2))
  refine h2.congr_deriv ?_
  simp only [GG, LL, Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
  refine Eq.trans (congrArg₂ _ rfl (congrArg₂ _ rfl ?_)) (mul_assoc _ _ _).symm
  push_cast
  ring

lemma NN_lower {c₁ s₁ : ℝ} (hc : |c₁| ≤ 1) (hs : 0 ≤ s₁) (x z : E ι) (θ : ℝ) :
    s₁ ^ 2 / 2 * ‖z‖ ^ 2 - 4 * ‖x‖ ^ 2 ≤ NN c₁ s₁ x z θ := by
  unfold NN
  set a := c₁ - Real.cos θ
  have ha : |a| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_cos_le_one θ]
  have ha2 : a ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have h1 : |2 * a * s₁ * ⟪x, z⟫| ≤ 2 * (|a| * ‖x‖) * (s₁ * ‖z‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_two]
    have := abs_real_inner_le_norm x z
    calc 2 * |a| * s₁ * |⟪x, z⟫| ≤ 2 * |a| * s₁ * (‖x‖ * ‖z‖) := by gcongr
      _ = _ := by ring
  have h2 := neg_abs_le (2 * a * s₁ * ⟪x, z⟫)
  have h3 : a ^ 2 * ‖x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by gcongr
  have h4 : (|a| * ‖x‖) ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (2 * (|a| * ‖x‖) - s₁ * ‖z‖)]

lemma NN_upper {c₁ s₁ : ℝ} (hc : |c₁| ≤ 1) (hs : 0 ≤ s₁) (hs1 : s₁ ≤ 1) (x z : E ι) (θ : ℝ) :
    |NN c₁ s₁ x z θ| ≤ 4 * (‖x‖ + ‖z‖) ^ 2 ∧ |NN' c₁ s₁ x z θ| ≤ 4 * (‖x‖ + ‖z‖) ^ 2 := by
  unfold NN NN'
  set a := c₁ - Real.cos θ
  have ha : |a| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_cos_le_one θ]
  have ha2 : a ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hsi := Real.abs_sin_le_one θ
  have hi := abs_real_inner_le_norm x z
  have hx := norm_nonneg x
  have hz := norm_nonneg z
  have hxz := mul_nonneg hx hz
  have e1 : |2 * a * s₁ * ⟪x, z⟫| ≤ 4 * (‖x‖ * ‖z‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_two]
    calc 2 * |a| * s₁ * |⟪x, z⟫| ≤ 2 * 2 * 1 * (‖x‖ * ‖z‖) := by gcongr
      _ = _ := by ring
  have e2 : |a ^ 2 * ‖x‖ ^ 2| ≤ 4 * ‖x‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  have e3 : |s₁ ^ 2 * ‖z‖ ^ 2| ≤ 1 * ‖z‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; gcongr; exact pow_le_one₀ hs hs1
  have e4 : |2 * a * Real.sin θ * ‖x‖ ^ 2| ≤ 4 * ‖x‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2)]
    calc 2 * |a| * |Real.sin θ| * ‖x‖ ^ 2 ≤ 2 * 2 * 1 * ‖x‖ ^ 2 := by gcongr
      _ = _ := by ring
  have e5 : |2 * Real.sin θ * s₁ * ⟪x, z⟫| ≤ 2 * (‖x‖ * ‖z‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_two]
    calc 2 * |Real.sin θ| * s₁ * |⟪x, z⟫| ≤ 2 * 1 * 1 * (‖x‖ * ‖z‖) := by gcongr
      _ = _ := by ring
  constructor
  · refine (abs_add_three _ _ _).trans ?_
    nlinarith [sq_nonneg ‖z‖]
  · refine (abs_add_le _ _).trans ?_
    nlinarith [sq_nonneg ‖z‖]

lemma dil_subst (f : E ι → ℝ) (x : E ι) {c₁ s₁ : ℝ} (hs₁ : 0 < s₁) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι)) =
      ∫ z, f (c₁ • x + s₁ • z) * GG c₁ s₁ x z θ := by
  rw [int_gamma]
  set H : E ι → ℝ := fun z => f (Real.cos θ • x + Real.sin θ • z) * rho z with hH
  set R : ℝ := s₁ / Real.sin θ with hR
  have hR0 : 0 < R := by positivity
  set w : E ι := ((c₁ - Real.cos θ) / Real.sin θ) • x with hw
  have h1 := integral_add_right_eq_self (μ := (volume : Measure (E ι))) H w
  have h2 := Measure.integral_comp_smul (volume : Measure (E ι)) (fun z => H (z + w)) R
  rw [h1, abs_of_pos (by positivity), smul_eq_mul] at h2
  have h3 : ∫ z, H z = ∫ z, R ^ (Module.finrank ℝ (E ι)) * H (R • z + w) := by
    rw [integral_const_mul, h2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h3]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hH]
  have e1 : Real.cos θ • x + Real.sin θ • (R • z + w) = c₁ • x + s₁ • z := by
    rw [smul_add, smul_smul, hw, smul_smul, hR, mul_div_cancel₀ _ hθ.ne', mul_div_cancel₀ _ hθ.ne',
      sub_smul]
    abel
  have e2 : ‖R • z + w‖ ^ 2 = NN c₁ s₁ x z θ / Real.sin θ ^ 2 := by
    rw [hw, hR, @norm_add_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
      RCLike.conj_to_real, NN]
    rw [real_inner_comm x z]
    field_simp
    ring
  rw [e1, rho, GG, e2, finrank_euclideanSpace]
  have e3 : R ^ (Fintype.card ι) =
      Real.exp ((Fintype.card ι : ℝ) * (Real.log s₁ - Real.log (Real.sin θ))) := by
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hs₁, Real.exp_log hθ]
  rw [e3, Real.exp_sub, show -(NN c₁ s₁ x z θ / Real.sin θ ^ 2) / 2 =
    -(NN c₁ s₁ x z θ / (2 * Real.sin θ ^ 2)) by field_simp, Real.exp_neg]
  ring

/-- derivative of the Gaussian smoothing along the rotation path -/
lemma dil {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (x : E ι) {θ₁ : ℝ}
    (h₁ : 0 < Real.sin θ₁) :
    HasDerivAt (fun θ : ℝ => ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι)))
      (-(∫ z, f (Real.cos θ₁ • x + Real.sin θ₁ • z) * ⟪x, z⟫ ∂(stdGaussian (E ι))) +
        (Real.cos θ₁ / Real.sin θ₁) * ∫ z, f (Real.cos θ₁ • x + Real.sin θ₁ • z) *
          (‖z‖ ^ 2 - Fintype.card ι) ∂(stdGaussian (E ι))) θ₁ := by
  set c₁ := Real.cos θ₁ with hc₁
  set s₁ := Real.sin θ₁ with hs₁
  have hc1 : |c₁| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : s₁ ≤ 1 := Real.sin_le_one _
  set σ := s₁ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set κ : ℝ := (2 * Real.pi) ^ (-m / 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hU : {θ : ℝ | σ < Real.sin θ} ∈ 𝓝 θ₁ :=
    (isOpen_lt continuous_const Real.continuous_sin).mem_nhds (by
      change σ < Real.sin θ₁; rw [← hs₁, hσ]; linarith)
  have hfm : Measurable fun z : E ι => f (c₁ • x + s₁ • z) := hf.comp (by fun_prop)
  have hGc : ∀ θ, Continuous fun z : E ι => GG c₁ s₁ x z θ := by
    intro θ; unfold GG NN; fun_prop
  have hLc : ∀ θ, Continuous fun z : E ι => LL c₁ s₁ x z θ := by
    intro θ; unfold LL NN NN'; fun_prop
  have hGle : ∀ θ, σ < Real.sin θ → ∀ z : E ι, GG c₁ s₁ x z θ ≤
      κ * (Real.exp (m * (Real.log s₁ - Real.log σ) + 2 * ‖x‖ ^ 2) *
        Real.exp (-(s₁ ^ 2 / 4) * ‖z‖ ^ 2)) := by
    intro θ hθ z
    unfold GG
    rw [← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hκ0
    have hθ0 : 0 < Real.sin θ := hσ0.trans hθ
    have l1 : Real.log σ ≤ Real.log (Real.sin θ) := Real.log_le_log hσ0 hθ.le
    have l2 : m * (Real.log s₁ - Real.log (Real.sin θ)) ≤ m * (Real.log s₁ - Real.log σ) := by
      gcongr
    have hN := NN_lower hc1 h₁.le x z θ
    have hN0 : 0 ≤ NN c₁ s₁ x z θ := by
      have : NN c₁ s₁ x z θ = ‖(c₁ - Real.cos θ) • x + s₁ • z‖ ^ 2 := by
        rw [@norm_add_sq_real]
        simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
          RCLike.conj_to_real, NN]
        ring
      rw [this]; positivity
    have l3 : NN c₁ s₁ x z θ / 2 ≤ NN c₁ s₁ x z θ / (2 * Real.sin θ ^ 2) := by
      apply div_le_div_of_nonneg_left hN0 (by positivity)
      have : Real.sin θ ^ 2 ≤ 1 := pow_le_one₀ hθ0.le (Real.sin_le_one _)
      linarith
    change m * (Real.log s₁ - Real.log (Real.sin θ)) - _ ≤ _
    nlinarith
  have hG0 : ∀ θ, ∀ z : E ι, 0 ≤ GG c₁ s₁ x z θ := by
    intro θ z; unfold GG; positivity
  have hLle : ∀ θ, σ < Real.sin θ → ∀ z : E ι, |LL c₁ s₁ x z θ| ≤
      (m / σ + 6 * (1 + ‖x‖) ^ 2 / σ ^ 4) * (1 + ‖z‖) ^ 2 := by
    intro θ hθ z
    have hθ0 : 0 < Real.sin θ := hσ0.trans hθ
    have hsi : Real.sin θ ≤ 1 := Real.sin_le_one _
    obtain ⟨u1, u2⟩ := NN_upper hc1 h₁.le hs1 x z θ
    have hco := Real.abs_cos_le_one θ
    have hW : (‖x‖ + ‖z‖) ^ 2 ≤ (1 + ‖x‖) ^ 2 * (1 + ‖z‖) ^ 2 := by
      rw [← mul_pow]
      have hx := norm_nonneg x
      have hz := norm_nonneg z
      gcongr
      nlinarith [mul_nonneg hx hz]
    have hz1 : 1 ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
    unfold LL
    refine (abs_sub _ _).trans ?_
    have p1 : |-m * (Real.cos θ / Real.sin θ)| ≤ m / σ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hm0, abs_div, abs_of_pos hθ0, mul_div_assoc']
      have : m * |Real.cos θ| ≤ m * 1 := by gcongr
      calc _ ≤ m * 1 / σ := by gcongr
        _ = _ := by rw [mul_one]
    have p2 : |(NN' c₁ s₁ x z θ * (2 * Real.sin θ ^ 2) -
        NN c₁ s₁ x z θ * (4 * Real.sin θ * Real.cos θ)) / (2 * Real.sin θ ^ 2) ^ 2| ≤
        6 * (‖x‖ + ‖z‖) ^ 2 / σ ^ 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (2 * Real.sin θ ^ 2) ^ 2)]
      have q1 : |NN' c₁ s₁ x z θ * (2 * Real.sin θ ^ 2) -
          NN c₁ s₁ x z θ * (4 * Real.sin θ * Real.cos θ)| ≤ 24 * (‖x‖ + ‖z‖) ^ 2 := by
        refine (abs_sub _ _).trans ?_
        have r1 : |NN' c₁ s₁ x z θ * (2 * Real.sin θ ^ 2)| ≤ 4 * (‖x‖ + ‖z‖) ^ 2 * 2 := by
          rw [abs_mul]
          gcongr
          rw [abs_of_nonneg (by positivity)]
          have : Real.sin θ ^ 2 ≤ 1 := pow_le_one₀ hθ0.le hsi
          linarith
        have r2 : |NN c₁ s₁ x z θ * (4 * Real.sin θ * Real.cos θ)| ≤
            4 * (‖x‖ + ‖z‖) ^ 2 * 4 := by
          rw [abs_mul]
          gcongr
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc 4 * Real.sin θ * |Real.cos θ| ≤ 4 * 1 * 1 := by gcongr
            _ = 4 := by norm_num
        linarith
      calc _ ≤ 24 * (‖x‖ + ‖z‖) ^ 2 / (2 * σ ^ 2) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    have p3 : m / σ ≤ m / σ * (1 + ‖z‖) ^ 2 := le_mul_of_one_le_right (by positivity) hz1
    have p4 : 6 * (‖x‖ + ‖z‖) ^ 2 / σ ^ 4 ≤ 6 * ((1 + ‖x‖) ^ 2 * (1 + ‖z‖) ^ 2) / σ ^ 4 := by gcongr
    calc _ ≤ m / σ * (1 + ‖z‖) ^ 2 + 6 * ((1 + ‖x‖) ^ 2 * (1 + ‖z‖) ^ 2) / σ ^ 4 := by
          exact add_le_add (p1.trans p3) (p2.trans p4)
      _ = _ := by ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := (volume : Measure (E ι))) (s := {θ : ℝ | σ < Real.sin θ}) (x₀ := θ₁)
    (F := fun θ z => f (c₁ • x + s₁ • z) * GG c₁ s₁ x z θ)
    (F' := fun θ z => f (c₁ • x + s₁ • z) * (GG c₁ s₁ x z θ * LL c₁ s₁ x z θ))
    (bound := fun z => (κ * Real.exp (m * (Real.log s₁ - Real.log σ) + 2 * ‖x‖ ^ 2) *
      (m / σ + 6 * (1 + ‖x‖) ^ 2 / σ ^ 4)) *
      ((1 + ‖z‖) ^ 2 * Real.exp (-(s₁ ^ 2 / 4) * ‖z‖ ^ 2)))
    hU (.of_forall fun θ => (hfm.mul (hGc θ).measurable).aestronglyMeasurable)
    ?_ (hfm.mul ((hGc _).mul (hLc _)).measurable).aestronglyMeasurable
    (.of_forall fun z θ hθ => ?_)
    ((integrable_poly_gauss (by positivity) 2).const_mul _)
    (.of_forall fun z θ hθ => (GG_deriv c₁ s₁ x z (hσ0.trans hθ)).const_mul _)
  · have hev : (fun θ : ℝ => ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι))) =ᶠ[𝓝 θ₁]
        fun θ => ∫ z, f (c₁ • x + s₁ • z) * GG c₁ s₁ x z θ := by
      filter_upwards [hU] with θ hθ
      exact dil_subst f x h₁ (hσ0.trans hθ)
    refine (key.2.congr_of_eventuallyEq hev).congr_deriv ?_
    have hG1 : ∀ z : E ι, GG c₁ s₁ x z θ₁ = rho z := by
      intro z
      unfold GG NN rho
      rw [← hc₁, ← hs₁]
      congr 2
      field_simp
      ring
    have hL1 : ∀ z : E ι, LL c₁ s₁ x z θ₁ = -⟪x, z⟫ + c₁ / s₁ * (‖z‖ ^ 2 - m) := by
      intro z
      unfold LL NN NN'
      rw [← hc₁, ← hs₁]
      field_simp
      ring
    simp only [hG1, hL1]
    have i1 : Integrable (fun z => f (c₁ • x + s₁ • z) * ⟪x, z⟫) (stdGaussian (E ι)) := by
      refine integrable_of_poly (hfm.mul (by fun_prop)) ‖x‖ 1 fun z => ?_
      rw [abs_mul]
      have h2 := abs_real_inner_le_norm x z
      calc _ ≤ 1 * (‖x‖ * ‖z‖) := by gcongr; exact hf1 _
        _ ≤ _ := by nlinarith [norm_nonneg x]
    have i2 : Integrable (fun z => f (c₁ • x + s₁ • z) * (‖z‖ ^ 2 - m)) (stdGaussian (E ι)) := by
      refine integrable_of_poly (hfm.mul (by fun_prop)) (1 + m) 2 fun z => ?_
      rw [abs_mul]
      have h3 : |‖z‖ ^ 2 - m| ≤ ‖z‖ ^ 2 + m := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hm0]
      calc _ ≤ 1 * (‖z‖ ^ 2 + m) := by gcongr; exact hf1 _
        _ ≤ _ := by nlinarith [norm_nonneg z, mul_nonneg hm0 (norm_nonneg z), sq_nonneg ‖z‖,
            mul_nonneg hm0 (sq_nonneg ‖z‖)]
    have h4 := int_gamma (fun z : E ι => f (c₁ • x + s₁ • z) * (-⟪x, z⟫ + c₁ / s₁ * (‖z‖ ^ 2 - m)))
    rw [show (∫ z, f (c₁ • x + s₁ • z) * (rho z * (-⟪x, z⟫ + c₁ / s₁ * (‖z‖ ^ 2 - m)))) =
      ∫ z, f (c₁ • x + s₁ • z) * (-⟪x, z⟫ + c₁ / s₁ * (‖z‖ ^ 2 - m)) * rho z from
      integral_congr_ae (.of_forall fun z => by ring), ← h4]
    have h5 := integral_add i1.neg (i2.const_mul (c₁ / s₁))
    simp only [Pi.neg_apply, integral_neg, integral_const_mul] at h5
    rw [← h5]
    refine integral_congr_ae (.of_forall fun z => ?_)
    ring
  · refine ((integrable_poly_gauss (ι := ι) (a := s₁ ^ 2 / 4) (by positivity) 0).const_mul
      (κ * Real.exp (m * (Real.log s₁ - Real.log σ) + 2 * ‖x‖ ^ 2))).mono'
      (hfm.mul (hGc _).measurable).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 _ _), pow_zero, one_mul, mul_assoc]
    calc _ ≤ 1 * _ := mul_le_mul (hf1 _) (hGle θ₁ (by rw [← hs₁, hσ]; linarith) z) (hG0 _ _) zero_le_one
      _ = _ := one_mul _
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hG0 _ _)]
    calc _ ≤ 1 * ((κ * (Real.exp (m * (Real.log s₁ - Real.log σ) + 2 * ‖x‖ ^ 2) *
          Real.exp (-(s₁ ^ 2 / 4) * ‖z‖ ^ 2))) *
          ((m / σ + 6 * (1 + ‖x‖) ^ 2 / σ ^ 4) * (1 + ‖z‖) ^ 2)) := by
          refine mul_le_mul (hf1 _) ?_ (mul_nonneg (hG0 _ _) (abs_nonneg _)) zero_le_one
          exact mul_le_mul (hGle θ hθ z) (hLle θ hθ z) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- intersection of half-spaces, each pushed outwards by `r` -/
def hs (T : Set (E ι × ℝ)) (r : ℝ) : Set (E ι) := {x | ∀ p ∈ T, ⟪p.1, x⟫ ≤ p.2 + r * ‖p.1‖}

def Good (T : Set (E ι × ℝ)) : Prop := ∀ p ∈ T, p.1 ≠ 0

lemma hs_closed (T : Set (E ι × ℝ)) (r : ℝ) : IsClosed (hs T r) := by
  have : hs T r = ⋂ p ∈ T, {x : E ι | ⟪p.1, x⟫ ≤ p.2 + r * ‖p.1‖} := by ext; simp [hs]
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_le (by fun_prop) (by fun_prop)

lemma hs_meas (T : Set (E ι × ℝ)) (r : ℝ) : MeasurableSet (hs T r) := (hs_closed T r).measurableSet

lemma gauss_short {J : Set ℝ} {r : ℝ} (h : ∀ t ∈ J, ∀ t' ∈ J, t ≤ t' → t' - t ≤ r) :
    gaussianReal 0 1 J ≤ ENNReal.ofReal r := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have hr : 0 ≤ r := by simpa using h t₀ ht₀ t₀ ht₀ le_rfl
  have hsub : J ⊆ Icc (sInf J) (sInf J + r) := by
    intro t ht
    have hlb : ∀ t' ∈ J, t - r ≤ t' := by
      intro t' ht'
      rcases le_total t' t with h1 | h1
      · linarith [h t' ht' t ht h1]
      · linarith
    exact ⟨csInf_le ⟨t - r, hlb⟩ ht, by linarith [le_csInf ⟨t₀, ht₀⟩ hlb]⟩
  refine (measure_mono hsub).trans ?_
  rw [gaussianReal_apply _ one_ne_zero]
  calc ∫⁻ x in Icc (sInf J) (sInf J + r), gaussianPDF 0 1 x
      ≤ ∫⁻ x in Icc (sInf J) (sInf J + r), 1 := by
        refine lintegral_mono fun x => ?_
        rw [gaussianPDF, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        have h1 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ ?_
          rw [Real.one_le_sqrt]
          have := Real.pi_gt_three
          simp; linarith
        have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_div]
          have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
          linarith
        calc _ ≤ (1 : ℝ) * 1 := by gcongr
          _ = 1 := one_mul _
    _ = ENNReal.ofReal r := by simp

lemma slice [DecidableEq ι] (T : Set (E ι × ℝ)) (b : ℝ) (j : ι) (ρ : ℝ) :
    stdGaussian (E ι) (hs T b \ {x | x + ρ • EuclideanSpace.single j (1 : ℝ) ∈ hs T b}) ≤
      ENNReal.ofReal |ρ| := by
  set B : Set (E ι) := hs T b \ {x | x + ρ • EuclideanSpace.single j (1 : ℝ) ∈ hs T b} with hB
  have hBm : MeasurableSet B := (hs_meas T b).diff
    ((by fun_prop : Measurable fun x : E ι => x + ρ • EuclideanSpace.single j (1 : ℝ)) (hs_meas T b))
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hBm]
  set B' : Set (ι → ℝ) := WithLp.toLp 2 ⁻¹' B with hB'
  have hBm' : MeasurableSet B' := (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → E ι)) hBm
  rw [← lintegral_indicator_one hBm', lintegral_eq_lmarginal_univ (fun _ : ι => (0 : ℝ)),
    lmarginal_erase' (μ := fun _ : ι => gaussianReal 0 1) _ (measurable_one.indicator hBm') (Finset.mem_univ j)]
  calc _ ≤ (∫⋯∫⁻_Finset.univ.erase j, (fun _ => ENNReal.ofReal |ρ|)
          ∂(fun _ : ι => gaussianReal 0 1)) (fun _ => (0 : ℝ)) := by
        refine lmarginal_mono (μ := fun _ : ι => gaussianReal 0 1) (s := Finset.univ.erase j)
          (fun x => ?_) _
        have hm : MeasurableSet {t : ℝ | Function.update x j t ∈ B'} :=
          (measurable_update x : Measurable (Function.update x j)) hBm'
        have : (fun t : ℝ => B'.indicator (1 : (ι → ℝ) → ℝ≥0∞) (Function.update x j t)) =
            {t : ℝ | Function.update x j t ∈ B'}.indicator 1 := by
          ext t; simp [Set.indicator]
        simp only
        rw [this, lintegral_indicator_one hm]
        apply gauss_short
        -- linear formula for the constraints on the line
        have hup : ∀ (p : E ι) (t : ℝ), ⟪p, (WithLp.toLp 2 (Function.update x j t) : E ι)⟫ =
            ⟪p, (WithLp.toLp 2 (Function.update x j 0) : E ι)⟫ + t * p j := by
          intro p t
          have : (WithLp.toLp 2 (Function.update x j t) : E ι) =
              WithLp.toLp 2 (Function.update x j 0) + t • EuclideanSpace.single j (1 : ℝ) := by
            ext i
            by_cases hi : i = j
            · subst hi; simp
            · simp [hi]
          rw [this, inner_add_right, inner_smul_right]
          simp [EuclideanSpace.inner_single_right]
        intro t ht t' ht' htt
        by_contra hlt
        push Not at hlt
        obtain ⟨h1, h1'⟩ := ht
        obtain ⟨h2, h2'⟩ := ht'
        have mid : ∀ τ, t ≤ τ → τ ≤ t' → (WithLp.toLp 2 (Function.update x j τ) : E ι) ∈ hs T b := by
          intro τ h3 h4 p hp
          have a1 := h1 p hp
          have a2 := h2 p hp
          rw [hup] at a1 a2 ⊢
          rcases le_total 0 (p.1 j) with h0 | h0
          · have := mul_le_mul_of_nonneg_right h4 h0; linarith
          · have := mul_le_mul_of_nonpos_right h3 h0; linarith
        have tr : ∀ τ : ℝ, (WithLp.toLp 2 (Function.update x j τ) : E ι) +
            ρ • EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Function.update x j (τ + ρ)) := by
          intro τ
          ext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi]
        rcases le_total 0 ρ with h0 | h0
        · rw [abs_of_nonneg h0] at hlt
          apply h1'
          simp only [mem_ofPred_eq]
          rw [tr]; exact mid _ (by linarith) (by linarith)
        · rw [abs_of_nonpos h0] at hlt
          apply h2'
          simp only [mem_ofPred_eq]
          rw [tr]; exact mid _ (by linarith) (by linarith)
    _ = ENNReal.ofReal |ρ| := by
        simp [lmarginal]

/-- Gaussian anti-concentration near the boundary of an intersection of half-spaces. -/
lemma anti [DecidableEq ι] {T : Set (E ι × ℝ)} (hT : Good T) {a b : ℝ} (hab : a ≤ b) :
    (stdGaussian (E ι)).real (hs T b \ hs T a) ≤
      2 * Fintype.card ι * √(Fintype.card ι) * (b - a) := by
  set m := Fintype.card ι with hm
  set r : ℝ := √m * (b - a) with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hsub : hs T b \ hs T a ⊆ ⋃ j : ι,
      ((hs T b \ {x | x + r • EuclideanSpace.single j (1 : ℝ) ∈ hs T b}) ∪
      (hs T b \ {x | x + (-r) • EuclideanSpace.single j (1 : ℝ) ∈ hs T b})) := by
    rintro x ⟨hxb, hxa⟩
    simp only [hs, mem_ofPred_eq, not_forall, not_le] at hxa
    obtain ⟨p, hp, hlt⟩ := hxa
    have hp0 : 0 < ‖p.1‖ := norm_pos_iff.2 (hT p hp)
    have hex : ∃ j, ‖p.1‖ ≤ √m * |p.1 j| := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ j, (m : ℝ) * (p.1 j) ^ 2 < ‖p.1‖ ^ 2 := by
        intro j
        have := hcon j
        have h2 : (√m * |p.1 j|) ^ 2 < ‖p.1‖ ^ 2 := by gcongr
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs] at h2
      have hne : Nonempty ι := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        exact hT p hp (Subsingleton.elim _ _)
      have h3 : ∑ j : ι, (m : ℝ) * (p.1 j) ^ 2 < ∑ j : ι, ‖p.1‖ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h1 j
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at h3
      simp [hm] at h3
    obtain ⟨j, hj⟩ := hex
    have hrj : (b - a) * ‖p.1‖ ≤ r * |p.1 j| := by
      rw [hr, mul_comm √_ (b - a), mul_assoc]
      exact mul_le_mul_of_nonneg_left hj (by linarith)
    have hval : ∀ ρ : ℝ, ⟪p.1, x + ρ • EuclideanSpace.single j (1 : ℝ)⟫ = ⟪p.1, x⟫ + ρ * p.1 j := by
      intro ρ
      rw [inner_add_right, inner_smul_right]
      simp [EuclideanSpace.inner_single_right]
    refine mem_iUnion.2 ⟨j, ?_⟩
    rcases le_total 0 (p.1 j) with h0 | h0
    · left
      refine ⟨hxb, fun hc => ?_⟩
      have := hc p hp
      rw [hval] at this
      rw [abs_of_nonneg h0] at hrj
      linarith
    · right
      refine ⟨hxb, fun hc => ?_⟩
      have := hc p hp
      rw [hval] at this
      rw [abs_of_nonpos h0] at hrj
      linarith
  have hmeas : stdGaussian (E ι) (hs T b \ hs T a) ≤ ENNReal.ofReal (2 * m * √m * (b - a)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    calc _ ≤ ∑ j : ι, (ENNReal.ofReal r + ENNReal.ofReal r) := by
          refine Finset.sum_le_sum fun j _ => (measure_union_le _ _).trans ?_
          refine add_le_add ((slice T b j r).trans ?_) ((slice T b j (-r)).trans ?_)
          · rw [abs_of_nonneg hr0]
          · rw [abs_neg, abs_of_nonneg hr0]
      _ = ENNReal.ofReal (2 * m * √m * (b - a)) := by
          rw [← ENNReal.ofReal_add hr0 hr0, Finset.sum_const, Finset.card_univ, ← hm,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hr]
          congr 1; ring
  have h0 : 0 ≤ 2 * (m : ℝ) * √m * (b - a) := by
    have : 0 ≤ b - a := by linarith
    positivity
  exact ENNReal.toReal_le_of_le_ofReal h0 hmeas

noncomputable def P1 (f : E ι → ℝ) (s : ℝ) (u a : E ι) : ℝ :=
  ∫ z, f (u + s • z) * ⟪a, z⟫ ∂(stdGaussian (E ι))
noncomputable def P2 (f : E ι → ℝ) (s : ℝ) (u a : E ι) : ℝ :=
  ∫ z, f (u + s • z) * (⟪a, z⟫ ^ 2 - ‖a‖ ^ 2) ∂(stdGaussian (E ι))
noncomputable def P3 (f : E ι → ℝ) (s : ℝ) (u a b : E ι) : ℝ :=
  ∫ z, f (u + s • z) * ((⟪a, z⟫ ^ 2 - ‖a‖ ^ 2) * ⟪b, z⟫ - 2 * ⟪a, z⟫ * ⟪a, b⟫) ∂(stdGaussian (E ι))

lemma bd1 (a z : E ι) : |⟪a, z⟫| ≤ ‖a‖ * (1 + ‖z‖) := by
  refine (abs_real_inner_le_norm a z).trans ?_
  nlinarith [norm_nonneg a]

lemma bd2 (a z : E ι) : |⟪a, z⟫ ^ 2 - ‖a‖ ^ 2| ≤ ‖a‖ ^ 2 * (1 + ‖z‖) ^ 2 := by
  have h := abs_real_inner_le_norm a z
  have h2 : ⟪a, z⟫ ^ 2 ≤ (‖a‖ * ‖z‖) ^ 2 := by rw [← sq_abs]; gcongr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖a‖, norm_nonneg z, mul_nonneg (sq_nonneg ‖a‖) (norm_nonneg z),
    sq_nonneg ⟪a, z⟫, sq_nonneg (‖a‖ * ‖z‖)]

lemma bd3 (a b z : E ι) : |(⟪a, z⟫ ^ 2 - ‖a‖ ^ 2) * ⟪b, z⟫ - 2 * ⟪a, z⟫ * ⟪a, b⟫| ≤
    (‖a‖ ^ 2 * ‖b‖) * (3 * (1 + ‖z‖) ^ 3) := by
  refine (abs_sub _ _).trans ?_
  have h1 : |(⟪a, z⟫ ^ 2 - ‖a‖ ^ 2) * ⟪b, z⟫| ≤
      (‖a‖ ^ 2 * (1 + ‖z‖) ^ 2) * (‖b‖ * (1 + ‖z‖)) := by
    rw [abs_mul]; gcongr
    · exact bd2 a z
    · exact bd1 b z
  have h2 : |2 * ⟪a, z⟫ * ⟪a, b⟫| ≤ 2 * (‖a‖ * (1 + ‖z‖)) * (‖a‖ * ‖b‖) := by
    rw [abs_mul, abs_mul, abs_two]; gcongr
    · exact bd1 a z
    · exact abs_real_inner_le_norm a b
  have h3 : (1 + ‖z‖) ≤ (1 + ‖z‖) ^ 3 := le_self_pow₀ (by linarith [norm_nonneg z]) (by norm_num)
  have h4 : 0 ≤ ‖a‖ ^ 2 * ‖b‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

lemma T0 {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {s : ℝ} (hs : s ≠ 0)
    (u a : E ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z, f (u + t • a + s • z) ∂(stdGaussian (E ι)))
      (s⁻¹ * P1 f s (u + t₀ • a) a) t₀ := by
  have := deriv_gen hf hf1 (q := fun _ => 1) (q' := fun _ => 0) (C := 1) continuous_const
    continuous_const (fun z => by
      simp only [abs_one, one_mul]; exact one_le_pow₀ (by linarith [norm_nonneg z]))
    (fun z => by simp; positivity) a (fun z t => by simpa using hasDerivAt_const t (1 : ℝ)) hs u t₀
  simpa [P1] using this

lemma T1 {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {s : ℝ} (hs : s ≠ 0)
    (u a : E ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => P1 f s (u + t • a) a) (s⁻¹ * P2 f s (u + t₀ • a) a) t₀ := by
  have := deriv_gen hf hf1 (q := fun z => ⟪a, z⟫) (q' := fun _ => ‖a‖ ^ 2) (C := ‖a‖ + ‖a‖ ^ 2)
    (by fun_prop) continuous_const (fun z => by
      have h3 : (1 + ‖z‖) ≤ (1 + ‖z‖) ^ 3 := le_self_pow₀ (by linarith [norm_nonneg z]) (by norm_num)
      have := bd1 a z
      have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg a)
      have h6 : 0 ≤ ‖a‖ ^ 2 * (1 + ‖z‖) ^ 3 := by positivity
      linarith)
    (fun z => by
      have h3 : 1 ≤ (1 + ‖z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg z])
      rw [abs_of_nonneg (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖a‖)
      have h6 : 0 ≤ ‖a‖ * (1 + ‖z‖) ^ 3 := by positivity
      linarith) a (fun z t => by
      have h := ((hasDerivAt_id t).mul_const (‖a‖ ^ 2)).const_sub ⟪a, z⟫
      refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [inner_sub_right, inner_smul_right]) hs u t₀
  simpa [P1, P2, sq] using this

lemma T2 {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {s : ℝ} (hs : s ≠ 0)
    (u a b : E ι) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => P2 f s (u + t • b) a) (s⁻¹ * P3 f s (u + t₀ • b) a b) t₀ := by
  have := deriv_gen hf hf1 (q := fun z => ⟪a, z⟫ ^ 2 - ‖a‖ ^ 2)
    (q' := fun z => 2 * ⟪a, z⟫ * ⟪a, b⟫) (C := ‖a‖ ^ 2 + 2 * ‖a‖ ^ 2 * ‖b‖)
    (by fun_prop) (by fun_prop) (fun z => by
      have h3 : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 3 :=
        pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num)
      have := bd2 a z
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖a‖)
      have h6 : 0 ≤ 2 * ‖a‖ ^ 2 * ‖b‖ * (1 + ‖z‖) ^ 3 := by positivity
      linarith)
    (fun z => by
      have h3 : (1 + ‖z‖) ≤ (1 + ‖z‖) ^ 3 := le_self_pow₀ (by linarith [norm_nonneg z]) (by norm_num)
      have h2 : |2 * ⟪a, z⟫ * ⟪a, b⟫| ≤ 2 * (‖a‖ * (1 + ‖z‖)) * (‖a‖ * ‖b‖) := by
        rw [abs_mul, abs_mul, abs_two]; gcongr
        · exact bd1 a z
        · exact abs_real_inner_le_norm a b
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * ‖a‖ ^ 2 * ‖b‖)
      have h6 : 0 ≤ ‖a‖ ^ 2 * (1 + ‖z‖) ^ 3 := by positivity
      nlinarith) b (fun z t => by
      have h := (((hasDerivAt_id t).mul_const ⟪a, b⟫).const_sub ⟪a, z⟫).pow 2
      have h' := h.sub_const (‖a‖ ^ 2)
      refine (h'.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · simp [inner_sub_right, inner_smul_right]
      · simp [inner_sub_right, inner_smul_right]) hs u t₀
  exact this

noncomputable def C3 (ι : Type) [Fintype ι] : ℝ := ∫ z, 3 * (1 + ‖z‖) ^ 3 ∂(stdGaussian (E ι))

lemma C3_nonneg : 0 ≤ C3 ι := integral_nonneg fun z => by positivity

lemma int3 {f : E ι → ℝ} (hf : Measurable f) {B : ℝ} (hf1 : ∀ x, |f x| ≤ B) (s : ℝ) (u a b : E ι) :
    Integrable (fun z => f (u + s • z) * ((⟪a, z⟫ ^ 2 - ‖a‖ ^ 2) * ⟪b, z⟫ - 2 * ⟪a, z⟫ * ⟪a, b⟫))
      (stdGaussian (E ι)) := by
  refine integrable_of_poly ((hf.comp (by fun_prop)).mul (by fun_prop))
    (B * ((‖a‖ ^ 2 * ‖b‖) * 3)) 3 fun z => ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf1 0)
  rw [abs_mul]
  calc _ ≤ B * ((‖a‖ ^ 2 * ‖b‖) * (3 * (1 + ‖z‖) ^ 3)) := by
        gcongr
        · exact hf1 _
        · exact bd3 a b z
    _ = _ := by ring

lemma P3_bound {f : E ι → ℝ} (hf : Measurable f) {B : ℝ} (hf1 : ∀ x, |f x| ≤ B) (s : ℝ)
    (u a b : E ι) : |P3 f s u a b| ≤ B * C3 ι * (‖a‖ ^ 2 * ‖b‖) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf1 0)
  unfold P3
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ z, (B * (‖a‖ ^ 2 * ‖b‖)) * (3 * (1 + ‖z‖) ^ 3) ∂(stdGaussian (E ι)) := by
        refine norm_integral_le_of_norm_le (((integrable_poly 3).const_mul 3).const_mul _)
          (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (hf1 _) (bd3 a b z) (abs_nonneg _) hB).trans (le_of_eq ?_)
        ring
    _ = _ := by rw [integral_const_mul, C3]; ring

/-- changing the smoothing scale -/
lemma P3_scale {f g : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (hg : Measurable g)
    (hg1 : ∀ x, |g x| ≤ 1) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : ∀ u : E ι, ∫ z, f (u + s • z) ∂(stdGaussian (E ι)) =
      ∫ z, g (u + s' • z) ∂(stdGaussian (E ι))) (u a b : E ι) :
    s⁻¹ ^ 3 * P3 f s u a b = s'⁻¹ ^ 3 * P3 g s' u a b := by
  have h1 : ∀ u a : E ι, s⁻¹ * P1 f s u a = s'⁻¹ * P1 g s' u a := by
    intro u a
    have e1 := T0 hf hf1 hs u a 0
    have e2 := T0 hg hg1 hs' u a 0
    rw [show (fun t : ℝ => ∫ z, f (u + t • a + s • z) ∂(stdGaussian (E ι))) =
      fun t : ℝ => ∫ z, g (u + t • a + s' • z) ∂(stdGaussian (E ι)) from
      funext fun t => h (u + t • a)] at e1
    simpa using e1.unique e2
  have h2 : ∀ u a : E ι, s⁻¹ * (s⁻¹ * P2 f s u a) = s'⁻¹ * (s'⁻¹ * P2 g s' u a) := by
    intro u a
    have e1 := (T1 hf hf1 hs u a 0).const_mul s⁻¹
    have e2 := (T1 hg hg1 hs' u a 0).const_mul s'⁻¹
    rw [show (fun t : ℝ => s⁻¹ * P1 f s (u + t • a) a) =
      fun t : ℝ => s'⁻¹ * P1 g s' (u + t • a) a from funext fun t => h1 (u + t • a) a] at e1
    simpa using e1.unique e2
  have e1 := ((T2 hf hf1 hs u a b 0).const_mul s⁻¹).const_mul s⁻¹
  have e2 := ((T2 hg hg1 hs' u a b 0).const_mul s'⁻¹).const_mul s'⁻¹
  rw [show (fun t : ℝ => s⁻¹ * (s⁻¹ * P2 f s (u + t • b) a)) =
    fun t : ℝ => s'⁻¹ * (s'⁻¹ * P2 g s' (u + t • b) a) from
    funext fun t => h2 (u + t • b) a] at e1
  have := e1.unique e2
  simp only [zero_smul, add_zero] at this
  calc _ = s⁻¹ * (s⁻¹ * (s⁻¹ * P3 f s u a b)) := by ring
    _ = _ := by rw [this]; ring

lemma cf_sum (A : E ι →L[ℝ] E ι) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (s : ℝ) (t : E ι) :
    charFun (((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
      (fun p : E ι × E ι => A p.1 + s • p.2)) t =
      Complex.exp (-((‖A t‖ ^ 2 + s ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have h : ∀ p : E ι × E ι, Complex.exp (⟪A p.1 + s • p.2, t⟫ * Complex.I) =
      Complex.exp (⟪p.1, A t⟫ * Complex.I) * Complex.exp (⟪p.2, s • t⟫ * Complex.I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, hA, inner_smul_left, inner_smul_right]
    congr 1
    simp; ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : E ι => Complex.exp (⟪x, A t⟫ * Complex.I))
    (fun x : E ι => Complex.exp (⟪x, s • t⟫ * Complex.I)), ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add, norm_smul]
  congr 1
  have e : ((‖s‖ * ‖t‖ : ℝ) : ℂ) ^ 2 = ((s ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e]
  push_cast; ring

lemma law_eq (A R : E ι →L[ℝ] E ι) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (s s' : ℝ)
    (h : ∀ t, ‖A t‖ ^ 2 + s ^ 2 * ‖t‖ ^ 2 = ‖R t‖ ^ 2 + s' ^ 2 * ‖t‖ ^ 2) :
    ((stdGaussian (E ι)).prod (stdGaussian (E ι))).map (fun p : E ι × E ι => A p.1 + s • p.2) =
    ((stdGaussian (E ι)).prod (stdGaussian (E ι))).map (fun p : E ι × E ι => R p.1 + s' • p.2) := by
  have h1 : IsProbabilityMeasure (((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
    (fun p : E ι × E ι => A p.1 + s • p.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have h2 : IsProbabilityMeasure (((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
    (fun p : E ι × E ι => R p.1 + s' • p.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  rw [cf_sum A hA, cf_sum R hR, h]

lemma avg_meas {ν : Measure (E ι)} [IsProbabilityMeasure ν] {f : E ι → ℝ} (hf : Measurable f)
    (A : E ι → E ι) (hA : Measurable A) : Measurable fun v => ∫ y, f (A y + v) ∂ν := by
  have : StronglyMeasurable (Function.uncurry fun (v y : E ι) => f (A y + v)) :=
    (hf.comp (by fun_prop)).stronglyMeasurable
  exact this.integral_prod_right.measurable

lemma avg_le {ν : Measure (E ι)} [IsProbabilityMeasure ν] {f : E ι → ℝ}
    (hf1 : ∀ x, |f x| ≤ 1) (A : E ι → E ι) (v : E ι) : |∫ y, f (A y + v) ∂ν| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f (A y + v)) (C := 1)
    (.of_forall fun y => hf1 _)
  simpa using this

lemma bdd_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) : Integrable f ν :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (.of_forall hf1)

/-- third derivative bound for the averaged smoothed indicator -/
lemma P3_main {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    {ν : Measure (E ι)} [IsProbabilityMeasure ν] (L R : E ι →L[ℝ] E ι)
    (hL : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {c s δ : ℝ} (hs : 0 < s)
    (h : ∀ t, c ^ 2 * ‖L t‖ ^ 2 + s ^ 2 * ‖t‖ ^ 2 = ‖R t‖ ^ 2 + 1 / 2 * ‖t‖ ^ 2)
    (hδ : ∀ v, |∫ y, f (c • y + v) ∂ν - ∫ y, f (c • L y + v) ∂(stdGaussian (E ι))| ≤ δ)
    (u a b : E ι) :
    |P3 (fun v => ∫ y, f (c • y + v) ∂ν) s u a b| ≤
      (C3 ι * (δ + 3 * s ^ 3)) * (‖a‖ ^ 2 * ‖b‖) := by
  set F : E ι → ℝ := fun v => ∫ y, f (c • y + v) ∂ν with hF
  set G : E ι → ℝ := fun v => ∫ y, f (c • L y + v) ∂(stdGaussian (E ι)) with hG
  set K : E ι → ℝ := fun v => ∫ y, f (R y + v) ∂(stdGaussian (E ι)) with hK
  have mF : Measurable F := avg_meas hf (fun y => c • y) (by fun_prop)
  have mG : Measurable G := avg_meas hf (fun y => c • L y) (by fun_prop)
  have mK : Measurable K := avg_meas hf (fun y => R y) (by fun_prop)
  have bF : ∀ x, |F x| ≤ 1 := avg_le hf1 _
  have bG : ∀ x, |G x| ≤ 1 := avg_le hf1 _
  have bK : ∀ x, |K x| ≤ 1 := avg_le hf1 _
  set s' : ℝ := (√2)⁻¹ with hs'
  have hs'0 : 0 < s' := by positivity
  have hs'2 : s' ^ 2 = 1 / 2 := by rw [hs', inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hscale : ∀ u : E ι, ∫ z, G (u + s • z) ∂(stdGaussian (E ι)) =
      ∫ z, K (u + s' • z) ∂(stdGaussian (E ι)) := by
    intro u
    have hl := law_eq (c • L) R (fun x y => by simp [inner_smul_left, inner_smul_right, hL]) hR s s'
      (fun t => by
        have := h t
        rw [hs'2]
        simp only [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        linarith)
    have hm : Measurable fun w : E ι => f (u + w) := hf.comp (by fun_prop)
    have e1 : ∫ w, f (u + w) ∂(((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
        (fun p : E ι × E ι => (c • L) p.1 + s • p.2)) = ∫ z, G (u + s • z) ∂(stdGaussian (E ι)) := by
      rw [integral_map (by fun_prop) hm.aestronglyMeasurable, integral_prod_symm]
      · refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [hG]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [smul_apply]
        congr 1; abel
      · exact bdd_int (hf.comp (by fun_prop)) fun _ => hf1 _
    have e2 : ∫ w, f (u + w) ∂(((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
        (fun p : E ι × E ι => R p.1 + s' • p.2)) = ∫ z, K (u + s' • z) ∂(stdGaussian (E ι)) := by
      rw [integral_map (by fun_prop) hm.aestronglyMeasurable, integral_prod_symm]
      · refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [hK]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only
        congr 1; abel
      · exact bdd_int (hf.comp (by fun_prop)) fun _ => hf1 _
    rw [← e1, hl, e2]
  have h3 := P3_scale mG bG mK bK hs.ne' hs'0.ne' hscale u a b
  have h4 : P3 G s u a b = s ^ 3 * (s'⁻¹ ^ 3 * P3 K s' u a b) := by
    rw [← h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  have h5 : s'⁻¹ ^ 3 ≤ 3 := by
    rw [hs', inv_inv]
    have h6 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h7 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
      _ ≤ 3 := by rw [h6]; linarith
  have h8 : |P3 G s u a b| ≤ s ^ 3 * (3 * (C3 ι * (‖a‖ ^ 2 * ‖b‖))) := by
    rw [h4, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have := P3_bound mK bK s' u a b
    rw [one_mul] at this
    gcongr
  have h9 : P3 F s u a b = P3 (fun v => F v - G v) s u a b + P3 G s u a b := by
    unfold P3
    rw [← integral_add]
    · refine integral_congr_ae (.of_forall fun z => ?_)
      simp only; ring
    · exact int3 (mF.sub mG) (B := 2) (fun x => (abs_sub _ _).trans (by linarith [bF x, bG x])) s u a b
    · exact int3 mG bG s u a b
  rw [h9]
  refine (abs_add_le _ _).trans ?_
  have h10 := P3_bound (f := fun v => F v - G v) (mF.sub mG) hδ s u a b
  calc _ ≤ δ * C3 ι * (‖a‖ ^ 2 * ‖b‖) + s ^ 3 * (3 * (C3 ι * (‖a‖ ^ 2 * ‖b‖))) := add_le_add h10 h8
    _ = _ := by ring

lemma P1_meas {f : E ι → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (Function.uncurry (P1 f s)) := by
  have : StronglyMeasurable (fun p : (E ι × E ι) × E ι => f (p.1.1 + s • p.2) * ⟪p.1.2, p.2⟫) :=
    ((hf.comp (by fun_prop)).mul (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := stdGaussian (E ι))).measurable

lemma P2_meas {f : E ι → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (Function.uncurry (P2 f s)) := by
  have : StronglyMeasurable (fun p : (E ι × E ι) × E ι => f (p.1.1 + s • p.2) *
      (⟪p.1.2, p.2⟫ ^ 2 - ‖p.1.2‖ ^ 2)) :=
    ((hf.comp (by fun_prop)).mul (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := stdGaussian (E ι))).measurable

noncomputable def C1 (ι : Type) [Fintype ι] : ℝ := ∫ z, (1 + ‖z‖) ^ 1 ∂(stdGaussian (E ι))
noncomputable def C2 (ι : Type) [Fintype ι] : ℝ := ∫ z, (1 + ‖z‖) ^ 2 ∂(stdGaussian (E ι))

lemma P1_bound {f : E ι → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (s : ℝ) (u a : E ι) :
    |P1 f s u a| ≤ C1 ι * ‖a‖ := by
  unfold P1
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ z, ‖a‖ * (1 + ‖z‖) ^ 1 ∂(stdGaussian (E ι)) := by
        refine norm_integral_le_of_norm_le ((integrable_poly 1).const_mul _) (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, pow_one]
        exact (mul_le_mul (hf1 _) (bd1 a z) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    _ = _ := by rw [integral_const_mul, C1]; ring

lemma P2_bound {f : E ι → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (s : ℝ) (u a : E ι) :
    |P2 f s u a| ≤ C2 ι * ‖a‖ ^ 2 := by
  unfold P2
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ z, ‖a‖ ^ 2 * (1 + ‖z‖) ^ 2 ∂(stdGaussian (E ι)) := by
        refine norm_integral_le_of_norm_le ((integrable_poly 2).const_mul _) (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf1 _) (bd2 a z) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    _ = _ := by rw [integral_const_mul, C2]; ring

lemma int_norm_of_cube {μ : Measure (E ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => ‖x‖ ^ 3) μ) : Integrable (fun x => ‖x‖) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simp only [Pi.add_apply]
  have := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - 1), mul_nonneg this (sq_nonneg (‖x‖ - 1))]

lemma int_sq_of_cube {μ : Measure (E ι)} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => ‖x‖ ^ 3) μ) : Integrable (fun x => ‖x‖ ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - 1), mul_nonneg this (sq_nonneg (‖x‖ - 1))]

/-- Taylor estimate for one summand -/
lemma summand {μ : Measure (E ι)} [IsProbabilityMeasure μ] (hμ : Integrable (fun x => ‖x‖ ^ 3) μ)
    (hmean : ∀ a, ∫ x, ⟪x, a⟫ ∂μ = 0) {g : E ι → ℝ} (mg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    {s c M : ℝ} (hs : 0 < s) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hM : 0 ≤ M)
    (hP : ∀ u a b, |P3 g s u a b| ≤ M * (‖a‖ ^ 2 * ‖b‖)) :
    |-(∫ x, P1 g s (c • x) x ∂μ) + (c / s) * ∫ x', ∫ x, P2 g s (c • x) x' ∂μ ∂μ| ≤
      2 * M * s⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 3 ∂μ := by
  have hsi : 0 < s⁻¹ := by positivity
  have n1 := int_norm_of_cube hμ
  have n2 := int_sq_of_cube hμ
  set β := ∫ x, ‖x‖ ^ 3 ∂μ with hβ
  -- variation of the second derivative
  have A2 : ∀ x x' : E ι, ∀ t : ℝ, 0 ≤ t → |P2 g s (t • x) x' - P2 g s 0 x'| ≤
      s⁻¹ * (M * (‖x'‖ ^ 2 * ‖x‖)) * t := by
    intro x x' t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
      (f := fun t : ℝ => P2 g s (0 + t • x) x') (f' := fun t => s⁻¹ * P3 g s (0 + t • x) x' x)
      (C := s⁻¹ * (M * (‖x'‖ ^ 2 * ‖x‖)))
      (fun t _ => (T2 mg bg hs.ne' 0 x' x t).hasDerivWithinAt)
      (fun t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsi]
        exact mul_le_mul_of_nonneg_left (hP _ _ _) hsi.le) convex_univ (mem_univ 0) (mem_univ t)
    simpa [abs_of_nonneg ht] using this
  have A1 : ∀ x : E ι, |P1 g s (c • x) x - P1 g s 0 x - c * (s⁻¹ * P2 g s 0 x)| ≤
      s⁻¹ ^ 2 * M * ‖x‖ ^ 3 := by
    intro x
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Icc (0 : ℝ) 1)
      (f := fun t : ℝ => P1 g s (0 + t • x) x - t * (s⁻¹ * P2 g s 0 x))
      (f' := fun t => s⁻¹ * P2 g s (0 + t • x) x - 1 * (s⁻¹ * P2 g s 0 x))
      (C := s⁻¹ ^ 2 * M * ‖x‖ ^ 3)
      (fun t _ => ((T1 mg bg hs.ne' 0 x t).sub
        ((hasDerivAt_id t).mul_const (s⁻¹ * P2 g s 0 x))).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, one_mul, ← mul_sub, abs_mul, abs_of_pos hsi, zero_add]
        have h1 := A2 x x t ht.1
        have h2 : s⁻¹ * (M * (‖x‖ ^ 2 * ‖x‖)) * t ≤ s⁻¹ * (M * (‖x‖ ^ 2 * ‖x‖)) * 1 := by
          gcongr; exact ht.2
        calc _ ≤ s⁻¹ * (s⁻¹ * (M * (‖x‖ ^ 2 * ‖x‖)) * 1) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hsi.le
          _ = _ := by ring) (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) ⟨hc0, hc1⟩
    have h3 : s⁻¹ ^ 2 * M * ‖x‖ ^ 3 * ‖c - 0‖ ≤ s⁻¹ ^ 2 * M * ‖x‖ ^ 3 * 1 := by
      gcongr
      rw [sub_zero, Real.norm_of_nonneg hc0]; exact hc1
    have h4 := this.trans h3
    simp only [zero_add, zero_smul, zero_mul, sub_zero, mul_one, Real.norm_eq_abs] at h4
    have e : P1 g s (c • x) x - P1 g s 0 x - c * (s⁻¹ * P2 g s 0 x) =
        P1 g s (c • x) x - c * (s⁻¹ * P2 g s 0 x) - P1 g s 0 x := by ring
    rw [e]; exact h4
  -- integrability
  have I1 : ∀ c : ℝ, Integrable (fun x => P1 g s (c • x) x) μ := fun c =>
    (n1.const_mul (C1 ι)).mono'
      (((P1_meas mg s).comp (by fun_prop : Measurable fun x : E ι => (c • x, x)))).aestronglyMeasurable
      (.of_forall fun x => P1_bound bg s _ _)
  have I2 : ∀ c : ℝ, Integrable (fun x => P2 g s (c • x) x) μ := fun c =>
    (n2.const_mul (C2 ι)).mono'
      (((P2_meas mg s).comp (by fun_prop : Measurable fun x : E ι => (c • x, x)))).aestronglyMeasurable
      (.of_forall fun x => P2_bound bg s _ _)
  have I10 := I1 0
  have I20 := I2 0
  simp only [zero_smul] at I10 I20
  have I3 : ∀ x', Integrable (fun x => P2 g s (c • x) x') μ := fun x' =>
    (integrable_const (C2 ι * ‖x'‖ ^ 2)).mono'
      (((P2_meas mg s).comp (by fun_prop : Measurable fun x : E ι => (c • x, x')))).aestronglyMeasurable
      (.of_forall fun x => P2_bound bg s _ _)
  have I4 : Integrable (fun x' => ∫ x, P2 g s (c • x) x' ∂μ) μ := by
    have hsm : StronglyMeasurable (fun p : E ι × E ι => P2 g s (c • p.2) p.1) :=
      ((P2_meas mg s).comp
        (by fun_prop : Measurable fun p : E ι × E ι => (c • p.2, p.1))).stronglyMeasurable
    refine (n2.const_mul (C2 ι)).mono' hsm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x' => ?_)
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => P2 g s (c • x) x')
      (C := C2 ι * ‖x'‖ ^ 2) (.of_forall fun x => P2_bound bg s _ _)
    simpa using this
  have M1 : ∫ x, P1 g s 0 x ∂μ = 0 := by
    unfold P1
    rw [integral_integral_swap]
    · rw [← integral_zero (E ι) ℝ (μ := stdGaussian (E ι))]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only
      rw [integral_const_mul, hmean, mul_zero]
    · refine ((n1.mul_prod (integrable_poly (ι := ι) 1))).mono'
        (((mg.comp (by fun_prop : Measurable fun p : E ι × E ι => (0 : E ι) + s • p.2)).mul
          (by fun_prop)).aestronglyMeasurable) (.of_forall fun p => ?_)
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, pow_one]
      exact (mul_le_mul (bg _) (bd1 p.1 p.2) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  -- the two error terms
  have E1 : |∫ x, (P1 g s (c • x) x - P1 g s 0 x - c * (s⁻¹ * P2 g s 0 x)) ∂μ| ≤
      s⁻¹ ^ 2 * M * β := by
    have := norm_integral_le_of_norm_le
      (f := fun x => P1 g s (c • x) x - P1 g s 0 x - c * (s⁻¹ * P2 g s 0 x))
      (hμ.const_mul (s⁻¹ ^ 2 * M)) (.of_forall A1)
    rwa [integral_const_mul] at this
  have E1' : ∫ x, (P1 g s (c • x) x - P1 g s 0 x - c * (s⁻¹ * P2 g s 0 x)) ∂μ =
      ∫ x, P1 g s (c • x) x ∂μ - c * (s⁻¹ * ∫ x, P2 g s 0 x ∂μ) := by
    have a := integral_sub ((I1 c).sub I10) ((I20.const_mul s⁻¹).const_mul c)
    have b := integral_sub (I1 c) I10
    simp only [Pi.sub_apply, integral_const_mul] at a b
    rw [b, M1, sub_zero] at a
    exact a
  have E2in : ∀ x', |∫ x, P2 g s (c • x) x' ∂μ - P2 g s 0 x'| ≤
      s⁻¹ * M * (2 / 3 * ‖x'‖ ^ 3 + 1 / 3 * β) := by
    intro x'
    have h1 : ∫ x, P2 g s (c • x) x' ∂μ - P2 g s 0 x' = ∫ x, (P2 g s (c • x) x' - P2 g s 0 x') ∂μ := by
      rw [integral_sub (I3 x') (integrable_const _)]; simp
    rw [h1, ← Real.norm_eq_abs]
    calc _ ≤ ∫ x, s⁻¹ * M * (2 / 3 * ‖x'‖ ^ 3 + 1 / 3 * ‖x‖ ^ 3) ∂μ := by
          refine norm_integral_le_of_norm_le
            (((integrable_const _).add (hμ.const_mul _)).const_mul _) (.of_forall fun x => ?_)
          refine (A2 x x' c hc0).trans ?_
          have h2 : ‖x'‖ ^ 2 * ‖x‖ ≤ 2 / 3 * ‖x'‖ ^ 3 + 1 / 3 * ‖x‖ ^ 3 := by
            have a0 := norm_nonneg x
            have b0 := norm_nonneg x'
            nlinarith [mul_nonneg (add_nonneg (mul_nonneg zero_le_two b0) a0)
              (sq_nonneg (‖x'‖ - ‖x‖))]
          calc s⁻¹ * (M * (‖x'‖ ^ 2 * ‖x‖)) * c ≤ s⁻¹ * (M * (‖x'‖ ^ 2 * ‖x‖)) * 1 := by gcongr
            _ = s⁻¹ * M * (‖x'‖ ^ 2 * ‖x‖) := by ring
            _ ≤ _ := by gcongr
      _ = _ := by
          rw [integral_const_mul, integral_add (integrable_const _) (hμ.const_mul _)]
          simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
          simp [hβ]
  have E2 : |∫ x', (∫ x, P2 g s (c • x) x' ∂μ - P2 g s 0 x') ∂μ| ≤ s⁻¹ * M * β := by
    have := norm_integral_le_of_norm_le (f := fun x' => ∫ x, P2 g s (c • x) x' ∂μ - P2 g s 0 x')
      (((hμ.const_mul (2 / 3)).add (integrable_const (1 / 3 * β))).const_mul (s⁻¹ * M))
      (.of_forall E2in)
    refine this.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hμ.const_mul _) (integrable_const _)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [← hβ]; ring
  have E2' : ∫ x', (∫ x, P2 g s (c • x) x' ∂μ - P2 g s 0 x') ∂μ =
      ∫ x', ∫ x, P2 g s (c • x) x' ∂μ ∂μ - ∫ x', P2 g s 0 x' ∂μ := integral_sub I4 I20
  rw [E1'] at E1
  rw [E2'] at E2
  set J1 := ∫ x, P1 g s (c • x) x ∂μ
  set J2 := ∫ x', ∫ x, P2 g s (c • x) x' ∂μ ∂μ
  set J3 := ∫ x, P2 g s 0 x ∂μ
  have hβ0 : 0 ≤ β := integral_nonneg fun x => by positivity
  have e : -J1 + c / s * J2 = -(J1 - c * (s⁻¹ * J3)) + c * s⁻¹ * (J2 - J3) := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * s⁻¹)]
  calc _ ≤ s⁻¹ ^ 2 * M * β + 1 * s⁻¹ * (s⁻¹ * M * β) := by gcongr
    _ = _ := by ring

noncomputable def QQ (f : E ι → ℝ) (s : ℝ) (u : E ι) : ℝ :=
  ∫ z, f (u + s • z) * (‖z‖ ^ 2 - Fintype.card ι) ∂(stdGaussian (E ι))

lemma bdQ (z : E ι) : |‖z‖ ^ 2 - (Fintype.card ι : ℝ)| ≤ (1 + Fintype.card ι) * (1 + ‖z‖) ^ 2 := by
  have hm0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h3 : |‖z‖ ^ 2 - (Fintype.card ι : ℝ)| ≤ ‖z‖ ^ 2 + Fintype.card ι := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hm0]
  refine h3.trans ?_
  nlinarith [norm_nonneg z, mul_nonneg hm0 (norm_nonneg z), sq_nonneg ‖z‖,
    mul_nonneg hm0 (sq_nonneg ‖z‖)]

lemma QQ_meas {f : E ι → ℝ} (hf : Measurable f) (s : ℝ) : Measurable (QQ f s) := by
  have : StronglyMeasurable (fun p : E ι × E ι => f (p.1 + s • p.2) *
      (‖p.2‖ ^ 2 - Fintype.card ι)) :=
    ((hf.comp (by fun_prop)).mul (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := stdGaussian (E ι))).measurable

lemma QQ_bound {f : E ι → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (s : ℝ) (u : E ι) :
    |QQ f s u| ≤ (1 + Fintype.card ι) * C2 ι := by
  unfold QQ
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ z, (1 + (Fintype.card ι : ℝ)) * (1 + ‖z‖) ^ 2 ∂(stdGaussian (E ι)) := by
        refine norm_integral_le_of_norm_le ((integrable_poly 2).const_mul _) (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf1 _) (bdQ z) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    _ = _ := by rw [integral_const_mul, C2]

/-- derivative of the whole interpolation path -/
lemma outer {ν : Measure (E ι)} [IsProbabilityMeasure ν] (hν : Integrable (fun x => ‖x‖) ν)
    {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {θ₁ : ℝ} (h₁ : 0 < Real.sin θ₁) :
    HasDerivAt (fun θ : ℝ => ∫ x, ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι)) ∂ν)
      (∫ x, (-(P1 f (Real.sin θ₁) (Real.cos θ₁ • x) x) +
        Real.cos θ₁ / Real.sin θ₁ * QQ f (Real.sin θ₁) (Real.cos θ₁ • x)) ∂ν) θ₁ := by
  set σ := Real.sin θ₁ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hU : {θ : ℝ | σ < Real.sin θ} ∈ 𝓝 θ₁ :=
    (isOpen_lt continuous_const Real.continuous_sin).mem_nhds (by
      change σ < Real.sin θ₁; rw [hσ]; linarith)
  have mF : ∀ θ : ℝ, Measurable fun x : E ι =>
      ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι)) := by
    intro θ
    have := (avg_meas (ν := stdGaussian (E ι)) hf (fun z => Real.sin θ • z) (by fun_prop)).comp
      (by fun_prop : Measurable fun x : E ι => Real.cos θ • x)
    have e : (fun x : E ι => ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι))) =
        (fun v => ∫ y, f (Real.sin θ • y + v) ∂(stdGaussian (E ι))) ∘ fun x => Real.cos θ • x := by
      funext x
      simp only [Function.comp_apply, add_comm]
    rw [e]; exact this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := ν)
    (s := {θ : ℝ | σ < Real.sin θ}) (x₀ := θ₁)
    (F := fun θ x => ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι)))
    (F' := fun θ x => -(P1 f (Real.sin θ) (Real.cos θ • x) x) +
        Real.cos θ / Real.sin θ * QQ f (Real.sin θ) (Real.cos θ • x))
    (bound := fun x => C1 ι * ‖x‖ + 1 / σ * ((1 + Fintype.card ι) * C2 ι))
    hU (.of_forall fun θ => (mF θ).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_).2
  · refine bdd_int (mF θ₁) fun x => ?_
    have := norm_integral_le_of_norm_le_const (μ := stdGaussian (E ι))
      (f := fun z => f (Real.cos θ₁ • x + Real.sin θ₁ • z)) (C := 1) (.of_forall fun y => hf1 _)
    simpa using this
  · refine Measurable.aestronglyMeasurable ?_
    have a1 := (P1_meas hf (Real.sin θ₁)).comp
      (by fun_prop : Measurable fun x : E ι => (Real.cos θ₁ • x, x))
    have a2 := (QQ_meas hf (Real.sin θ₁)).comp
      (by fun_prop : Measurable fun x : E ι => Real.cos θ₁ • x)
    exact a1.neg.add (a2.const_mul _)
  · refine .of_forall fun x θ hθ => ?_
    have hθ' : σ < Real.sin θ := hθ
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    refine add_le_add (P1_bound hf1 _ _ _) ?_
    refine mul_le_mul ?_ (QQ_bound hf1 _ _) (abs_nonneg _) (by positivity)
    rw [abs_div, abs_of_pos (hσ0.trans hθ')]
    exact div_le_div₀ zero_le_one (Real.abs_cos_le_one θ) hσ0 hθ'.le
  · exact (hν.const_mul _).add (integrable_const _)
  · refine .of_forall fun x θ hθ => ?_
    exact dil hf hf1 x (hσ0.trans hθ)

/-- averaging over an independent summand commutes with the Gaussian functionals -/
lemma avg_swap {ν : Measure (E ι)} [IsProbabilityMeasure ν] {f : E ι → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) {q : E ι → ℝ} (hq : Continuous q) {C : ℝ} {k : ℕ}
    (hqC : ∀ z, |q z| ≤ C * (1 + ‖z‖) ^ k) (c s : ℝ) (x : E ι) :
    ∫ y, ∫ z, f (c • (x + y) + s • z) * q z ∂(stdGaussian (E ι)) ∂ν =
      ∫ z, (∫ y, f (c • y + (c • x + s • z)) ∂ν) * q z ∂(stdGaussian (E ι)) := by
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    congr 2
    rw [smul_add]; abel
  · refine ((integrable_const (1 : ℝ)).mul_prod ((integrable_poly (ι := ι) k).const_mul C)).mono'
      (((hf.comp (by fun_prop : Measurable fun p : E ι × E ι => c • (x + p.1) + s • p.2)).mul
        (by fun_prop)).aestronglyMeasurable) (.of_forall fun p => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hf1 _) (hqC _) (abs_nonneg _) zero_le_one

section sums
variable {κ : Type*} [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : κ → Ω → E ι}

/-- expectation over an independent pair -/
lemma pair_int {U V : Ω → E ι} (hU : Measurable U) (hV : Measurable V) (hUV : IndepFun U V P)
    {G : E ι × E ι → ℝ} (hG : Measurable G) {K : E ι → ℝ} (hK : Integrable K (P.map U))
    (hGK : ∀ p, |G p| ≤ K p.1) :
    ∫ ω, G (U ω, V ω) ∂P = ∫ x, ∫ y, G (x, y) ∂(P.map V) ∂(P.map U) := by
  have h1 : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  have h2 : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
  have hi : Integrable G ((P.map U).prod (P.map V)) := by
    refine (hK.mul_prod (integrable_const (1 : ℝ))).mono' hG.aestronglyMeasurable
      (.of_forall fun p => ?_)
    simpa using hGK p
  rw [← integral_prod _ hi, ← hp, integral_map (by fun_prop) hG.aestronglyMeasurable]

lemma P1_sum {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (τ : ℝ) (u : E ι)
    (s : Finset κ) (a : κ → E ι) : P1 f τ u (∑ i ∈ s, a i) = ∑ i ∈ s, P1 f τ u (a i) := by
  unfold P1
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [sum_inner, Finset.mul_sum]
  · intro i _
    refine integrable_of_poly ((hf.comp (by fun_prop)).mul (by fun_prop)) ‖a i‖ 1 fun z => ?_
    rw [abs_mul, pow_one]
    exact (mul_le_mul (hf1 _) (bd1 (a i) z) (abs_nonneg _) zero_le_one).trans (one_mul _).le

lemma deriv_bound (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (s : Finset κ)
    (h3 : ∀ i ∈ s, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hmean : ∀ i ∈ s, ∀ a, ∫ ω, ⟪X i ω, a⟫ ∂P = 0)
    (hcov : ∀ a, ∑ i ∈ s, ∫ ω, ⟪X i ω, a⟫ ^ 2 ∂P = ‖a‖ ^ 2)
    {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {c τ M : ℝ} (hτ : 0 < τ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hM : 0 ≤ M)
    (hP : ∀ i ∈ s, ∀ u a b, |P3 (fun v => ∫ y, f (c • y + v)
      ∂(P.map (fun ω => ∑ j ∈ s.erase i, X j ω))) τ u a b| ≤ M * (‖a‖ ^ 2 * ‖b‖)) :
    |∫ x, (-(P1 f τ (c • x) x) + c / τ * QQ f τ (c • x)) ∂(P.map (fun ω => ∑ i ∈ s, X i ω))| ≤
      2 * M * τ⁻¹ ^ 2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 3 ∂P := by
  have hSm : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum _ fun i _ => hXm i
  have hTm : ∀ i, Measurable fun ω => ∑ j ∈ s.erase i, X j ω :=
    fun i => Finset.measurable_sum _ fun i _ => hXm i
  have pS : IsProbabilityMeasure (P.map (fun ω => ∑ i ∈ s, X i ω)) :=
    Measure.isProbabilityMeasure_map hSm.aemeasurable
  have pT : ∀ i, IsProbabilityMeasure (P.map (fun ω => ∑ j ∈ s.erase i, X j ω)) :=
    fun i => Measure.isProbabilityMeasure_map (hTm i).aemeasurable
  have pX : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
    fun i => Measure.isProbabilityMeasure_map (hXm i).aemeasurable
  have hUV : ∀ i, IndepFun (X i) (fun ω => ∑ j ∈ s.erase i, X j ω) P := by
    intro i
    have := (hind.indepFun_finsetSum_of_notMem hXm (Finset.notMem_erase i s)).symm
    convert this using 1
    funext ω; simp
  have hdec : ∀ i ∈ s, ∀ ω, ∑ j ∈ s, X j ω = X i ω + ∑ j ∈ s.erase i, X j ω :=
    fun i hi ω => (Finset.add_sum_erase s (fun j => X j ω) hi).symm
  have m3 : ∀ i ∈ s, Integrable (fun x => ‖x‖ ^ 3) (P.map (X i)) := fun i hi =>
    (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).2 (h3 i hi)
  have m1 : ∀ i ∈ s, Integrable (fun x => ‖x‖) (P.map (X i)) := fun i hi => int_norm_of_cube (m3 i hi)
  have m2 : ∀ i ∈ s, Integrable (fun x => ‖x‖ ^ 2) (P.map (X i)) := fun i hi => int_sq_of_cube (m3 i hi)
  set g : κ → E ι → ℝ := fun i v => ∫ y, f (c • y + v) ∂(P.map (fun ω => ∑ j ∈ s.erase i, X j ω))
    with hg
  have mg : ∀ i, Measurable (g i) := fun i => avg_meas hf (fun y => c • y) (by fun_prop)
  have bg : ∀ i x, |g i x| ≤ 1 := fun i => avg_le hf1 _
  -- first part
  have part1 : ∫ x, P1 f τ (c • x) x ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) =
      ∑ i ∈ s, ∫ x, P1 (g i) τ (c • x) x ∂(P.map (X i)) := by
    have e0 : ∫ x, P1 f τ (c • x) x ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) =
        ∫ ω, P1 f τ (c • ∑ i ∈ s, X i ω) (∑ i ∈ s, X i ω) ∂P :=
      integral_map (f := fun x => P1 f τ (c • x) x) hSm.aemeasurable (((P1_meas hf τ).comp
        (by fun_prop : Measurable fun x : E ι => (c • x, x)))).aestronglyMeasurable
    rw [e0]
    have e1 : ∀ ω, P1 f τ (c • ∑ i ∈ s, X i ω) (∑ i ∈ s, X i ω) =
        ∑ i ∈ s, P1 f τ (c • ∑ i ∈ s, X i ω) (X i ω) := fun ω => P1_sum hf hf1 _ _ _ _
    simp_rw [e1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hG : Measurable fun p : E ι × E ι => P1 f τ (c • (p.1 + p.2)) p.1 :=
        (P1_meas hf τ).comp (by fun_prop : Measurable fun p : E ι × E ι => (c • (p.1 + p.2), p.1))
      have e2 := pair_int (hXm i) (hTm i) (hUV i) hG ((m1 i hi).const_mul (C1 ι))
        (fun p => P1_bound hf1 _ _ _)
      simp only at e2
      simp_rw [hdec i hi]
      rw [e2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact avg_swap hf hf1 (q := fun z => ⟪x, z⟫) (by fun_prop) (C := ‖x‖) (k := 1)
        (fun z => by rw [pow_one]; exact bd1 x z) c τ x
    · intro i hi
      have hi1 : Integrable (fun ω => ‖X i ω‖) P :=
        (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).1 (m1 i hi)
      refine (hi1.const_mul (C1 ι)).mono' ?_ (.of_forall fun ω => P1_bound hf1 _ _ _)
      exact ((P1_meas hf τ).comp ((hSm.const_smul c).prodMk (hXm i))).aestronglyMeasurable
  -- second part
  have second : ∀ z : E ι, ∑ i ∈ s, ∫ x, (⟪x, z⟫ ^ 2 - ‖x‖ ^ 2) ∂(P.map (X i)) =
      ‖z‖ ^ 2 - Fintype.card ι := by
    intro z
    have i1 : ∀ (w : E ι), ∀ i ∈ s, Integrable (fun x => ⟪x, w⟫ ^ 2) (P.map (X i)) := by
      intro w i hi
      refine ((m2 i hi).const_mul (‖w‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← sq_abs, ← mul_pow, mul_comm]
      have := abs_real_inner_le_norm x w
      gcongr
    have e1 : ∀ w : E ι, ∑ i ∈ s, ∫ x, ⟪x, w⟫ ^ 2 ∂(P.map (X i)) = ‖w‖ ^ 2 := by
      intro w
      rw [← hcov w]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_map (hXm i).aemeasurable (by fun_prop)]
    have e2 : ∑ i ∈ s, ∫ x, ‖x‖ ^ 2 ∂(P.map (X i)) = Fintype.card ι := by
      classical
      have e3 : ∀ i ∈ s, ∫ x, ‖x‖ ^ 2 ∂(P.map (X i)) =
          ∑ j : ι, ∫ x, ⟪x, EuclideanSpace.basisFun ι ℝ j⟫ ^ 2 ∂(P.map (X i)) := by
        intro i hi
        rw [← integral_finsetSum _ fun j _ => i1 _ i hi]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        rw [(EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left]
      rw [Finset.sum_congr rfl e3, Finset.sum_comm]
      simp_rw [e1]
      simp
    rw [← e1 z, ← e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_sub (i1 z i hi) (m2 i hi)]
  have hQ : ∀ u : E ι, QQ f τ u = ∑ i ∈ s, ∫ x', P2 f τ u x' ∂(P.map (X i)) := by
    intro u
    have e1 : ∀ i ∈ s, ∫ x', P2 f τ u x' ∂(P.map (X i)) =
        ∫ z, f (u + τ • z) * ∫ x, (⟪x, z⟫ ^ 2 - ‖x‖ ^ 2) ∂(P.map (X i)) ∂(stdGaussian (E ι)) := by
      intro i hi
      unfold P2
      rw [integral_integral_swap]
      · refine integral_congr_ae (.of_forall fun z => ?_)
        simp only
        rw [integral_const_mul]
      · refine ((m2 i hi).mul_prod (integrable_poly (ι := ι) 2)).mono'
          (((hf.comp (by fun_prop : Measurable fun p : E ι × E ι => u + τ • p.2)).mul
            (by fun_prop)).aestronglyMeasurable) (.of_forall fun p => ?_)
        simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf1 _) (bd2 p.1 p.2) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    rw [Finset.sum_congr rfl e1, ← integral_finsetSum]
    · unfold QQ
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only
      rw [← Finset.mul_sum, second z]
    · intro i hi
      have hsm : StronglyMeasurable (fun p : E ι × E ι => ⟪p.2, p.1⟫ ^ 2 - ‖p.2‖ ^ 2) := by
        have : Continuous (fun p : E ι × E ι => ⟪p.2, p.1⟫ ^ 2 - ‖p.2‖ ^ 2) := by fun_prop
        exact this.stronglyMeasurable
      refine integrable_of_poly ((hf.comp (by fun_prop)).mul
        (hsm.integral_prod_right' (ν := P.map (X i))).measurable)
        (∫ x, ‖x‖ ^ 2 ∂(P.map (X i))) 2 fun z => ?_
      have h4 : |∫ x, (⟪x, z⟫ ^ 2 - ‖x‖ ^ 2) ∂(P.map (X i))| ≤
          (∫ x, ‖x‖ ^ 2 ∂(P.map (X i))) * (1 + ‖z‖) ^ 2 := by
        rw [← integral_mul_const, ← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le ((m2 i hi).mul_const _) (.of_forall fun x => bd2 x z)
      rw [abs_mul]
      exact (mul_le_mul (hf1 _) h4 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have part2 : ∫ x, QQ f τ (c • x) ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) =
      ∑ i ∈ s, ∫ x', ∫ x, P2 (g i) τ (c • x) x' ∂(P.map (X i)) ∂(P.map (X i)) := by
    have hj : ∀ i ∈ s, Integrable (Function.uncurry fun (x x' : E ι) => P2 f τ (c • x) x')
        ((P.map (fun ω => ∑ i ∈ s, X i ω)).prod (P.map (X i))) := by
      intro i hi
      refine ((integrable_const (C2 ι)).mul_prod (m2 i hi)).mono'
        ((P2_meas hf τ).comp (by fun_prop : Measurable fun p : E ι × E ι =>
          (c • p.1, p.2))).aestronglyMeasurable (.of_forall fun p => P2_bound hf1 _ _ _)
    simp_rw [hQ]
    have e := integral_finsetSum (μ := P.map (fun ω => ∑ i ∈ s, X i ω)) s
      (f := fun i x => ∫ x', P2 f τ (c • x) x' ∂(P.map (X i)))
      fun i hi => (hj i hi).integral_prod_left
    rw [e]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_integral_swap (hj i hi)]
    refine integral_congr_ae (.of_forall fun x' => ?_)
    simp only
    have hG : Measurable fun p : E ι × E ι => P2 f τ (c • (p.1 + p.2)) x' :=
      (P2_meas hf τ).comp (by fun_prop : Measurable fun p : E ι × E ι => (c • (p.1 + p.2), x'))
    have e2 := pair_int (hXm i) (hTm i) (hUV i) hG (integrable_const (C2 ι * ‖x'‖ ^ 2))
        (fun p => P2_bound hf1 _ _ _)
    have e0 : ∫ x, P2 f τ (c • x) x' ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) =
        ∫ ω, P2 f τ (c • ∑ i ∈ s, X i ω) x' ∂P :=
      integral_map (f := fun x => P2 f τ (c • x) x') hSm.aemeasurable (((P2_meas hf τ).comp
        (by fun_prop : Measurable fun x : E ι => (c • x, x')))).aestronglyMeasurable
    rw [e0]
    simp only at e2
    simp_rw [hdec i hi]
    rw [e2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact avg_swap hf hf1 (q := fun z => ⟪x', z⟫ ^ 2 - ‖x'‖ ^ 2) (by fun_prop) (C := ‖x'‖ ^ 2)
      (k := 2) (fun z => bd2 x' z) c τ x
  have iS : Integrable (fun x => ‖x‖) (P.map (fun ω => ∑ i ∈ s, X i ω)) := by
    rw [integrable_map_measure (by fun_prop) hSm.aemeasurable]
    refine (integrable_finsetSum s fun i hi => (integrable_map_measure (by fun_prop)
      (hXm i).aemeasurable).1 (m1 i hi)).mono' (by fun_prop) (.of_forall fun ω => ?_)
    simp only [Function.comp_apply, norm_norm]
    exact norm_sum_le _ _
  have j1 : Integrable (fun x => P1 f τ (c • x) x) (P.map (fun ω => ∑ i ∈ s, X i ω)) :=
    (iS.const_mul (C1 ι)).mono' ((P1_meas hf τ).comp
      (by fun_prop : Measurable fun x : E ι => (c • x, x))).aestronglyMeasurable
      (.of_forall fun x => P1_bound hf1 _ _ _)
  have j2 : Integrable (fun x => QQ f τ (c • x)) (P.map (fun ω => ∑ i ∈ s, X i ω)) :=
    (integrable_const _).mono' ((QQ_meas hf τ).comp
      (by fun_prop : Measurable fun x : E ι => c • x)).aestronglyMeasurable
      (.of_forall fun x => QQ_bound hf1 _ _)
  have tot : ∫ x, (-(P1 f τ (c • x) x) + c / τ * QQ f τ (c • x))
      ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) =
      ∑ i ∈ s, (-(∫ x, P1 (g i) τ (c • x) x ∂(P.map (X i))) +
        c / τ * ∫ x', ∫ x, P2 (g i) τ (c • x) x' ∂(P.map (X i)) ∂(P.map (X i))) := by
    have := integral_add j1.neg (j2.const_mul (c / τ))
    simp only [Pi.neg_apply, integral_neg, integral_const_mul] at this
    rw [this, part1, part2, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [tot, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have := summand (m3 i hi) (fun a => by
    rw [integral_map (hXm i).aemeasurable (by fun_prop)]; exact hmean i hi a) (mg i) (bg i) hτ hc0 hc1
    hM (hP i hi)
  have e : ∫ x, ‖x‖ ^ 3 ∂(P.map (X i)) = ∫ ω, ‖X i ω‖ ^ 3 ∂P :=
    integral_map (hXm i).aemeasurable (by fun_prop)
  rwa [e] at this

/-- comparison of the two ends of the interpolation path -/
lemma path (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (s : Finset κ)
    (h3 : ∀ i ∈ s, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hmean : ∀ i ∈ s, ∀ a, ∫ ω, ⟪X i ω, a⟫ ∂P = 0)
    (hcov : ∀ a, ∑ i ∈ s, ∫ ω, ⟪X i ω, a⟫ ^ 2 ∂P = ‖a‖ ^ 2)
    {f : E ι → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {δ θ₀ : ℝ} (h0 : 0 < θ₀)
    (h1 : θ₀ ≤ Real.pi / 2) (hδ : 0 ≤ δ)
    (hP : ∀ c τ : ℝ, 0 < c → c ≤ 1 → 0 < τ → c ^ 2 + τ ^ 2 = 1 →
      ∀ i ∈ s, ∀ u a b, |P3 (fun v => ∫ y, f (c • y + v)
        ∂(P.map (fun ω => ∑ j ∈ s.erase i, X j ω))) τ u a b| ≤
        (C3 ι * (δ + 3 * τ ^ 3)) * (‖a‖ ^ 2 * ‖b‖)) :
    |∫ x, ∫ z, f (Real.cos θ₀ • x + Real.sin θ₀ • z) ∂(stdGaussian (E ι))
      ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) - ∫ z, f z ∂(stdGaussian (E ι))| ≤
      2 * C3 ι * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 3 ∂P) * (3 + δ / Real.sin θ₀) := by
  have hSm : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_sum _ fun i _ => hXm i
  have pS : IsProbabilityMeasure (P.map (fun ω => ∑ i ∈ s, X i ω)) :=
    Measure.isProbabilityMeasure_map hSm.aemeasurable
  have iS : Integrable (fun x => ‖x‖) (P.map (fun ω => ∑ i ∈ s, X i ω)) := by
    rw [integrable_map_measure (by fun_prop) hSm.aemeasurable]
    refine (integrable_finsetSum s fun i hi => (?_ : Integrable (fun ω => ‖X i ω‖) P)).mono'
      (by fun_prop) (.of_forall fun ω => ?_)
    · have pX : IsProbabilityMeasure (P.map (X i)) :=
        Measure.isProbabilityMeasure_map (hXm i).aemeasurable
      exact (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).1
        (int_norm_of_cube ((integrable_map_measure (by fun_prop) (hXm i).aemeasurable).2 (h3 i hi)))
    · simp only [Function.comp_apply, norm_norm]
      exact norm_sum_le _ _
  set β := ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 3 ∂P with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
  have hC := C3_nonneg (ι := ι)
  set Φ : ℝ → ℝ := fun θ => ∫ x, ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdGaussian (E ι))
      ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) with hΦ
  set Φ' : ℝ → ℝ := fun θ => ∫ x, (-(P1 f (Real.sin θ) (Real.cos θ • x) x) +
        Real.cos θ / Real.sin θ * QQ f (Real.sin θ) (Real.cos θ • x))
      ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) with hΦ'
  set B : ℝ → ℝ := fun θ => 2 * C3 ι * β * (-(3 * Real.cos θ) - δ * (Real.cos θ / Real.sin θ)) with hB
  set B' : ℝ → ℝ := fun θ => 2 * C3 ι * β * (3 * Real.sin θ + δ * (Real.sin θ)⁻¹ ^ 2) with hB'
  have hsin : ∀ θ ∈ Icc θ₀ (Real.pi / 2), 0 < Real.sin θ := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (h0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have dΦ : ∀ θ ∈ Icc θ₀ (Real.pi / 2), HasDerivAt Φ (Φ' θ) θ := fun θ hθ =>
    outer iS hf hf1 (hsin θ hθ)
  have dB : ∀ θ ∈ Icc θ₀ (Real.pi / 2), HasDerivAt B (B' θ) θ := by
    intro θ hθ
    have hs := hsin θ hθ
    have a1 := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs.ne'
    have a2 := ((((Real.hasDerivAt_cos θ).const_mul 3).neg).sub (a1.const_mul δ)).const_mul
      (2 * C3 ι * β)
    refine a2.congr_deriv ?_
    simp only [hB']
    congr 1
    have hcs := Real.sin_sq_add_cos_sq θ
    have : -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 := by nlinarith
    rw [this]
    field_simp
    ring
  have hbd : ∀ θ ∈ Ioo θ₀ (Real.pi / 2), |Φ' θ| ≤ B' θ := by
    intro θ hθ
    have hs := hsin θ ⟨hθ.1.le, hθ.2.le⟩
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have := deriv_bound hXm hind s h3 hmean hcov hf hf1 (M := C3 ι * (δ + 3 * Real.sin θ ^ 3)) hs
      hc.le (Real.cos_le_one θ) (by positivity) (hP _ _ hc (Real.cos_le_one θ) hs (by
        rw [add_comm]; exact Real.sin_sq_add_cos_sq θ))
    refine this.trans (le_of_eq ?_)
    simp only [hB', ← hβ]
    field_simp
    ring
  have hint : interior (Icc θ₀ (Real.pi / 2)) = Ioo θ₀ (Real.pi / 2) := interior_Icc
  have m1 : MonotoneOn (fun θ => B θ - Φ θ) (Icc θ₀ (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ hθ => ((dB θ hθ).sub (dΦ θ hθ)).continuousAt.continuousWithinAt)
      (fun θ hθ => ?_) (fun θ hθ => ?_) <;> rw [hint] at hθ
    · exact ((dB θ ⟨hθ.1.le, hθ.2.le⟩).sub
        (dΦ θ ⟨hθ.1.le, hθ.2.le⟩)).differentiableAt.differentiableWithinAt
    · have e := ((dB θ ⟨hθ.1.le, hθ.2.le⟩).sub (dΦ θ ⟨hθ.1.le, hθ.2.le⟩)).deriv
      change 0 ≤ deriv (B - Φ) θ
      rw [e]
      linarith [(abs_le.1 (hbd θ hθ)).2]
  have m2 : MonotoneOn (fun θ => B θ + Φ θ) (Icc θ₀ (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ hθ => ((dB θ hθ).add (dΦ θ hθ)).continuousAt.continuousWithinAt)
      (fun θ hθ => ?_) (fun θ hθ => ?_) <;> rw [hint] at hθ
    · exact ((dB θ ⟨hθ.1.le, hθ.2.le⟩).add
        (dΦ θ ⟨hθ.1.le, hθ.2.le⟩)).differentiableAt.differentiableWithinAt
    · have e := ((dB θ ⟨hθ.1.le, hθ.2.le⟩).add (dΦ θ ⟨hθ.1.le, hθ.2.le⟩)).deriv
      change 0 ≤ deriv (B + Φ) θ
      rw [e]
      linarith [(abs_le.1 (hbd θ hθ)).1]
  have l1 := m1 (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
  have l2 := m2 (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
  have e1 : Φ (Real.pi / 2) = ∫ z, f z ∂(stdGaussian (E ι)) := by
    simp [hΦ]
  have e2 : B (Real.pi / 2) = 0 := by simp [hB]
  have hs0 := hsin θ₀ (left_mem_Icc.2 h1)
  have e3 : -B θ₀ ≤ 2 * C3 ι * β * (3 + δ / Real.sin θ₀) := by
    simp only [hB]
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : Real.cos θ₀ / Real.sin θ₀ ≤ 1 / Real.sin θ₀ := by
      gcongr; exact Real.cos_le_one _
    have a2 := mul_le_mul_of_nonneg_left a1 hδ
    have a3 := Real.cos_le_one θ₀
    have a4 : δ * (1 / Real.sin θ₀) = δ / Real.sin θ₀ := by ring
    linarith
  simp only at l1 l2
  rw [e1, e2] at l1 l2
  change |Φ θ₀ - _| ≤ _
  rw [abs_le]
  constructor <;> linarith
end sums

lemma rot {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ((stdGaussian (E ι)).prod (stdGaussian (E ι))).map (fun p : E ι × E ι => c • p.1 + s • p.2) =
      stdGaussian (E ι) := by
  have h1 : IsProbabilityMeasure (((stdGaussian (E ι)).prod (stdGaussian (E ι))).map
    (fun p : E ι × E ι => c • p.1 + s • p.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  have := cf_sum (ι := ι) (c • ContinuousLinearMap.id ℝ (E ι))
    (fun x y => by simp [inner_smul_left, inner_smul_right]) s t
  simp only [smul_apply, ContinuousLinearMap.id_apply] at this
  rw [this, charFun_stdGaussian, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← add_mul, h, one_mul]
  push_cast; rfl

noncomputable def ind (K : Set (E ι)) : E ι → ℝ := K.indicator 1

lemma ind_meas {K : Set (E ι)} (hK : MeasurableSet K) : Measurable (ind K) :=
  measurable_one.indicator hK

lemma ind_le (K : Set (E ι)) (x : E ι) : |ind K x| ≤ 1 := by
  unfold ind Set.indicator
  split_ifs <;> simp

lemma ind_int {α : Type*} [MeasurableSpace α] {ν : Measure α} {K : Set (E ι)}
    (hK : MeasurableSet K) {φ : α → E ι} (hφ : Measurable φ) :
    ∫ y, ind K (φ y) ∂ν = ν.real (φ ⁻¹' K) := by
  have : (fun y => ind K (φ y)) = (φ ⁻¹' K).indicator 1 := by
    funext y; rfl
  rw [this, integral_indicator_one (hφ hK)]

lemma hs_image (T : Set (E ι × ℝ)) (r : ℝ) (g : E ι × ℝ → E ι) (k : E ι × ℝ → ℝ) {φ : E ι → E ι}
    (h : ∀ p ∈ T, ∀ y, (⟪p.1, φ y⟫ ≤ p.2 + r * ‖p.1‖ ↔ ⟪g p, y⟫ ≤ k p)) :
    φ ⁻¹' (hs T r) = hs ((fun p => (g p, k p)) '' T) 0 := by
  ext y
  simp only [hs, mem_preimage, mem_ofPred_eq, forall_mem_image, zero_mul, add_zero]
  exact forall₂_congr fun p hp => h p hp y

lemma avg_lower {w : E ι → ℝ} (hw : Measurable w) {a δ A R : ℝ} (hδ : ∀ z, |w z| ≤ δ)
    (ha : ∀ z, ‖z‖ ≤ R → a ≤ w z) (hA : |∫ z, w z ∂(stdGaussian (E ι))| ≤ A)
    (hR : 3 / 4 ≤ (stdGaussian (E ι)).real {z | ‖z‖ ≤ R}) : a ≤ 4 / 3 * A + δ / 3 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  rcases le_total a 0 with h | h
  · have : 0 ≤ 4 / 3 * A + δ / 3 := by positivity
    linarith
  have hm : MeasurableSet {z : E ι | ‖z‖ ≤ R} := measurableSet_le (by fun_prop) (by fun_prop)
  have hi : Integrable ({z : E ι | ‖z‖ ≤ R}.indicator (1 : E ι → ℝ)) (stdGaussian (E ι)) :=
    (integrable_const (1 : ℝ)).indicator hm
  have h1 : ∫ z, ((a + δ) * {z : E ι | ‖z‖ ≤ R}.indicator (1 : E ι → ℝ) z - δ) ∂(stdGaussian (E ι)) ≤
      ∫ z, w z ∂(stdGaussian (E ι)) := by
    refine integral_mono ((hi.const_mul _).sub (integrable_const _))
      ((integrable_const δ).mono' hw.aestronglyMeasurable (.of_forall hδ)) fun z => ?_
    simp only
    by_cases hz : ‖z‖ ≤ R
    · rw [indicator_of_mem (by exact hz)]; simp; exact ha z hz
    · rw [indicator_of_notMem (by exact hz)]; simp; linarith [(abs_le.1 (hδ z)).1]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one hm] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 := mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ a + δ)
  have h3 := (le_abs_self _).trans hA
  linarith

noncomputable def RR (ι : Type) [Fintype ι] : ℝ := 4 * C1 ι

lemma C1_nonneg : 0 ≤ C1 ι := integral_nonneg fun z => by positivity

lemma RR_prob : 3 / 4 ≤ (stdGaussian (E ι)).real {z | ‖z‖ ≤ RR ι} := by
  have hm : MeasurableSet {z : E ι | ‖z‖ ≤ RR ι} := measurableSet_le (by fun_prop) (by fun_prop)
  have hc1 : 1 ≤ C1 ι := by
    have := integral_mono (μ := stdGaussian (E ι)) (integrable_const (1 : ℝ))
      (integrable_poly (ι := ι) 1) (fun z => by simp)
    simpa [C1] using this
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (E ι))
    (f := fun z : E ι => (1 + ‖z‖) ^ 1) (.of_forall fun z => by positivity) (integrable_poly 1) (RR ι)
  change RR ι * _ ≤ C1 ι at h1
  have h2 : (stdGaussian (E ι)).real {z | ‖z‖ ≤ RR ι}ᶜ ≤
      (stdGaussian (E ι)).real {z | RR ι ≤ (1 + ‖z‖) ^ 1} := by
    refine measureReal_mono fun z hz => ?_
    have hz' : ¬ ‖z‖ ≤ RR ι := hz
    change RR ι ≤ (1 + ‖z‖) ^ 1
    rw [pow_one]; linarith
  rw [probReal_compl_eq_one_sub hm] at h2
  unfold RR at *
  nlinarith

/-- removing the Gaussian smoothing -/
lemma desmooth [DecidableEq ι] {ν : Measure (E ι)} [IsProbabilityMeasure ν] {δ A c s : ℝ}
    (hs0 : 0 < s) (hc : 1 / 2 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1)
    (hδ : ∀ T, Good T → |ν.real (hs T 0) - (stdGaussian (E ι)).real (hs T 0)| ≤ δ)
    (hA : ∀ T, Good T → |∫ x, ∫ z, ind (hs T 0) (c • x + s • z) ∂(stdGaussian (E ι)) ∂ν -
      (stdGaussian (E ι)).real (hs T 0)| ≤ A) {T : Set (E ι × ℝ)} (hT : Good T) :
    |ν.real (hs T 0) - (stdGaussian (E ι)).real (hs T 0)| ≤
      4 / 3 * A + δ / 3 + 2 * Fintype.card ι * √(Fintype.card ι) * (4 * s * RR ι) := by
  have hc0 : 0 < c := by linarith
  have hR0 : 0 ≤ RR ι := by unfold RR; have := C1_nonneg (ι := ι); positivity
  set γ := stdGaussian (E ι) with hγ
  set R := RR ι with hR
  set κ := 2 * (Fintype.card ι : ℝ) * √(Fintype.card ι) * (4 * s * R) with hκ
  set T' : ℝ → Set (E ι × ℝ) := fun r => (fun p => (p.1, c * p.2 + r * ‖p.1‖)) '' T with hT'
  have gT' : ∀ r, Good (T' r) := by
    rintro r _ ⟨p, hp, rfl⟩; exact hT p hp
  have mem : ∀ r z x, x ∈ (fun x => c • x + s • z) ⁻¹' (hs (T' r) 0) ↔
      ∀ p ∈ T, c * ⟪p.1, x⟫ + s * ⟪p.1, z⟫ ≤ c * p.2 + r * ‖p.1‖ := by
    intro r z x
    simp only [hs, hT', mem_preimage, mem_ofPred_eq, forall_mem_image, zero_mul, add_zero,
      inner_add_right, inner_smul_right]
  have mK : ∀ r, MeasurableSet (hs (T' r) 0) := fun r => hs_meas _ _
  have mφ : ∀ z : E ι, Measurable fun x : E ι => c • x + s • z := fun z => by fun_prop
  set w : ℝ → E ι → ℝ := fun r z => ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0)) -
    γ.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0)) with hw
  have wm : ∀ (ν : Measure (E ι)) [IsProbabilityMeasure ν] (r : ℝ),
      Measurable fun z => ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0)) := by
    intro ν _ r
    have : (fun z => ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0))) =
        (fun v => ∫ x, ind (hs (T' r) 0) (c • x + v) ∂ν) ∘ fun z => s • z := by
      funext z
      simp only [Function.comp_apply]
      rw [ind_int (mK r) (mφ z)]
    rw [this]
    exact (avg_meas (ind_meas (mK r)) (fun x => c • x) (by fun_prop)).comp (by fun_prop)
  have wδ : ∀ r z, |w r z| ≤ δ := by
    intro r z
    have e := hs_image (T' r) 0 (fun p => p.1) (fun p => (p.2 - s * ⟪p.1, z⟫) / c)
      (φ := fun x => c • x + s • z) (fun p _ y => by
        rw [inner_add_right, inner_smul_right, inner_smul_right, le_div_iff₀ hc0]
        constructor <;> intro h <;> nlinarith)
    simp only [hw]
    rw [e]
    refine hδ _ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact gT' r p hp
  have wA : ∀ r, |∫ z, w r z ∂γ| ≤ A := by
    intro r
    have i1 : ∀ (ν : Measure (E ι)) [IsProbabilityMeasure ν],
        Integrable (fun z => ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0))) γ := by
      intro ν _
      refine bdd_int (wm ν r) fun z => ?_
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have i2 : ∀ (ν : Measure (E ι)) [IsProbabilityMeasure ν],
        ∫ z, ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' r) 0)) ∂γ =
          ∫ x, ∫ z, ind (hs (T' r) 0) (c • x + s • z) ∂γ ∂ν := by
      intro ν _
      rw [integral_integral_swap]
      · refine integral_congr_ae (.of_forall fun z => ?_)
        simp only
        rw [ind_int (mK r) (mφ z)]
      · exact bdd_int ((ind_meas (mK r)).comp
          (by fun_prop : Measurable fun p : E ι × E ι => c • p.1 + s • p.2)) fun p => ind_le _ _
    have i3 : ∫ x, ∫ z, ind (hs (T' r) 0) (c • x + s • z) ∂γ ∂γ = γ.real (hs (T' r) 0) := by
      have h1 := integral_prod (μ := γ) (ν := γ)
        (fun p : E ι × E ι => ind (hs (T' r) 0) (c • p.1 + s • p.2))
        (bdd_int ((ind_meas (mK r)).comp
          (by fun_prop : Measurable fun p : E ι × E ι => c • p.1 + s • p.2)) fun p => ind_le _ _)
      rw [← h1, ← integral_map (φ := fun p : E ι × E ι => c • p.1 + s • p.2) (by fun_prop)
        (ind_meas (mK r)).aestronglyMeasurable, rot hcs]
      exact ind_int (mK r) measurable_id
    simp only [hw]
    rw [integral_sub (i1 ν) (i1 γ), i2 ν, i2 γ, i3]
    exact hA _ (gT' r)
  have hcd : 2 * s * R / c ≤ 4 * s * R := by
    rw [div_le_iff₀ hc0]
    have : 0 ≤ s * R := by positivity
    nlinarith
  have hsr : 0 ≤ 2 * s * R / c := by positivity
  have hdiff : ∀ a b : ℝ, a ≤ b → b - a = 2 * s * R / c →
      γ.real (hs T b) ≤ γ.real (hs T a) + κ := by
    intro a b hab hba
    have h1 := anti hT hab
    have h2 : γ.real (hs T b) ≤ γ.real (hs T a) + γ.real (hs T b \ hs T a) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases hxa : x ∈ hs T a
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩
    have h3 : 2 * (Fintype.card ι : ℝ) * √(Fintype.card ι) * (b - a) ≤ κ := by
      rw [hba, hκ]; gcongr
    linarith
  have hin : ∀ p : E ι × ℝ, ∀ z : E ι, ‖z‖ ≤ R → |s * ⟪p.1, z⟫| ≤ s * R * ‖p.1‖ := by
    intro p z hz
    rw [abs_mul, abs_of_pos hs0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]; gcongr
  have up := avg_lower (w := w (s * R)) (a := ν.real (hs T 0) - γ.real (hs T 0) - κ)
    ((wm ν _).sub (wm γ _)) (wδ _) (fun z hz => by
      have h1 : ν.real (hs T 0) ≤ ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' (s * R)) 0)) := by
        refine measureReal_mono fun x hx => (mem _ _ _).2 fun p hp => ?_
        have a1 := hx p hp
        rw [zero_mul, add_zero] at a1
        have a2 := mul_le_mul_of_nonneg_left a1 hc0.le
        linarith [(abs_le.1 (hin p z hz)).2]
      have h2 : γ.real ((fun x => c • x + s • z) ⁻¹' (hs (T' (s * R)) 0)) ≤
          γ.real (hs T (2 * s * R / c)) := by
        refine measureReal_mono fun x hx p hp => ?_
        have a1 := (mem _ _ _).1 hx p hp
        refine le_of_mul_le_mul_left ?_ hc0
        have a2 : c * (p.2 + 2 * s * R / c * ‖p.1‖) = c * p.2 + 2 * s * R * ‖p.1‖ := by
          field_simp
        rw [a2]
        linarith [(abs_le.1 (hin p z hz)).1]
      have h3 := hdiff 0 (2 * s * R / c) hsr (by ring)
      simp only [hw]
      linarith) (wA _) RR_prob
  have dn := avg_lower (A := A) (w := fun z => -w (-(s * R)) z)
    (a := γ.real (hs T 0) - ν.real (hs T 0) - κ)
    ((wm ν _).sub (wm γ _)).neg (fun z => by rw [abs_neg]; exact wδ _ z) (fun z hz => by
      have h1 : ν.real ((fun x => c • x + s • z) ⁻¹' (hs (T' (-(s * R))) 0)) ≤ ν.real (hs T 0) := by
        refine measureReal_mono fun x hx p hp => ?_
        have a1 := (mem _ _ _).1 hx p hp
        refine le_of_mul_le_mul_left ?_ hc0
        rw [zero_mul, add_zero]
        linarith [(abs_le.1 (hin p z hz)).1]
      have h2 : γ.real (hs T (-(2 * s * R / c))) ≤
          γ.real ((fun x => c • x + s • z) ⁻¹' (hs (T' (-(s * R))) 0)) := by
        refine measureReal_mono fun x hx => (mem _ _ _).2 fun p hp => ?_
        have a1 := mul_le_mul_of_nonneg_left (hx p hp) hc0.le
        have a2 : c * (p.2 + -(2 * s * R / c) * ‖p.1‖) = c * p.2 - 2 * s * R * ‖p.1‖ := by
          field_simp
          ring
        rw [a2] at a1
        linarith [(abs_le.1 (hin p z hz)).2]
      have h3 := hdiff (-(2 * s * R / c)) 0 (by linarith) (by ring)
      simp only [hw]
      linarith) (by rw [integral_neg, abs_neg]; exact wA _) RR_prob
  rw [abs_le]
  constructor <;> linarith

section sq
open scoped MatrixOrder
lemma sqrt_props [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (∀ x y : E ι, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x, y⟫ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y⟫) ∧
    ∀ t : E ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) t‖ ^ 2 = t ⬝ᵥ S.mulVec t := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have h1 : ∀ x y : E ι, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x, y⟫ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y⟫ := by
    intro x y
    have := ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) y x
    rw [IsSelfAdjoint.adjoint_eq hsa] at this
    exact this
  refine ⟨h1, fun t => ?_⟩
  rw [← real_inner_self_eq_norm_sq, h1, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self _ hS.nonneg,
    Matrix.inner_toEuclideanCLM]

/-- square root of a quadratic form `α |t|² - η E⟨x,t⟩²` -/
lemma exists_sqrt [DecidableEq ι] {μ : Measure (E ι)} (m2 : Integrable (fun x => ‖x‖ ^ 2) μ)
    (α η : ℝ) (h : ∀ t : E ι, 0 ≤ α * ‖t‖ ^ 2 - η * ∫ x, ⟪x, t⟫ ^ 2 ∂μ) :
    ∃ L : E ι →L[ℝ] E ι, (∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) ∧
      ∀ t, ‖L t‖ ^ 2 = α * ‖t‖ ^ 2 - η * ∫ x, ⟪x, t⟫ ^ 2 ∂μ := by
  set M : Matrix ι ι ℝ := Matrix.of fun j k => ∫ x : E ι, x j * x k ∂μ with hM
  set S : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - η • M with hS
  have ii : ∀ j k, Integrable (fun x : E ι => x j * x k) μ := by
    intro j k
    refine m2.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le x j) (PiLp.norm_apply_le x k) (norm_nonneg _) (norm_nonneg _)
  have quadM : ∀ t : ι → ℝ, t ⬝ᵥ M.mulVec t = ∫ x, ⟪x, (WithLp.toLp 2 t : E ι)⟫ ^ 2 ∂μ := by
    intro t
    have e : ∀ x : E ι, ⟪x, (WithLp.toLp 2 t : E ι)⟫ ^ 2 = ∑ j, ∑ k, t j * t k * (x j * x k) := by
      intro x
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (ii j k).const_mul _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (ii j k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hM, Matrix.of_apply]; ring
  have quad : ∀ t : ι → ℝ, t ⬝ᵥ S.mulVec t =
      α * ‖(WithLp.toLp 2 t : E ι)‖ ^ 2 - η * ∫ x, ⟪x, (WithLp.toLp 2 t : E ι)⟫ ^ 2 ∂μ := by
    intro t
    rw [hS, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, quadM, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hpos : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · refine Matrix.IsHermitian.ext fun j k => ?_
      simp only [hS, hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, star_trivial,
        Matrix.one_apply, mul_comm, eq_comm]
    · rw [star_trivial, quad]; exact h _
  obtain ⟨p1, p2⟩ := sqrt_props hpos
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S), p1, fun t => ?_⟩
  rw [p2, quad]

end sq

noncomputable def CB (ι : Type) [Fintype ι] : ℝ := 2 * (Fintype.card ι : ℝ) * √(Fintype.card ι)
noncomputable def MM (ι : Type) [Fintype ι] : ℝ := 24 * C3 ι + 1
noncomputable def DD (ι : Type) [Fintype ι] : ℝ :=
  24 * C3 ι + 12 * CB ι * RR ι * MM ι * 4 + 2 * MM ι + 4

lemma int_ind_preimage {ν : Measure (E ι)} {T T' : Set (E ι × ℝ)} {φ : E ι → E ι} (hφ : Measurable φ)
    (h : φ ⁻¹' (hs T 0) = hs T' 0) : ∫ y, ind (hs T 0) (φ y) ∂ν = ν.real (hs T' 0) := by
  rw [ind_int (hs_meas _ _) hφ, h]

section induct
variable [DecidableEq ι] [Nonempty ι] {κ : Type*} [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 2000000 in
/-- Berry-Esseen for intersections of half-spaces, covariance one -/
lemma core (n : ℕ) : ∀ (X : κ → Ω → E ι) (s : Finset κ), s.card = n → (∀ i, Measurable (X i)) →
    iIndepFun X P → (∀ i ∈ s, Integrable (fun ω => ‖X i ω‖ ^ 3) P) →
    (∀ i ∈ s, ∀ a, ∫ ω, ⟪X i ω, a⟫ ∂P = 0) →
    (∀ a, ∑ i ∈ s, ∫ ω, ⟪X i ω, a⟫ ^ 2 ∂P = ‖a‖ ^ 2) →
    ∀ b : ℝ, 0 < b → ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ b → ∀ T, Good T →
    |(P.map (fun ω => ∑ i ∈ s, X i ω)).real (hs T 0) - (stdGaussian (E ι)).real (hs T 0)| ≤
      DD ι * b := by
  have hC3 := C3_nonneg (ι := ι)
  have hM1 : 1 ≤ MM ι := by unfold MM; linarith
  have hCB : 0 ≤ CB ι := by unfold CB; positivity
  have hRR : 0 ≤ RR ι := by unfold RR; have := C1_nonneg (ι := ι); positivity
  have hD4 : 2 * MM ι + 4 ≤ DD ι := by
    have : 0 ≤ 12 * CB ι * RR ι * MM ι * 4 := by positivity
    unfold DD; linarith
  have hD0 : 0 ≤ DD ι := by linarith
  induction n with
  | zero =>
    intro X s hs0 _ _ _ _ hcov
    exfalso
    rw [Finset.card_eq_zero] at hs0
    subst hs0
    obtain ⟨j⟩ := ‹Nonempty ι›
    have := hcov (EuclideanSpace.single j (1 : ℝ))
    simp at this
  | succ n ih =>
    intro X s hcard hXm hind h3 hmean hcov b hb hβ T hT
    have hSm : ∀ t : Finset κ, Measurable fun ω => ∑ i ∈ t, X i ω :=
      fun t => Finset.measurable_sum _ fun i _ => hXm i
    have pS : ∀ t : Finset κ, IsProbabilityMeasure (P.map (fun ω => ∑ i ∈ t, X i ω)) :=
      fun t => Measure.isProbabilityMeasure_map (hSm t).aemeasurable
    have triv : ∀ T : Set (E ι × ℝ), |(P.map (fun ω => ∑ i ∈ s, X i ω)).real (hs T 0) -
        (stdGaussian (E ι)).real (hs T 0)| ≤ 1 := by
      intro T
      rw [abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := P.map (fun ω => ∑ i ∈ s, X i ω)) (s := hs T 0),
        measureReal_le_one (μ := P.map (fun ω => ∑ i ∈ s, X i ω)) (s := hs T 0),
        measureReal_nonneg (μ := stdGaussian (E ι)) (s := hs T 0),
        measureReal_le_one (μ := stdGaussian (E ι)) (s := hs T 0)]
    by_cases hsmall : b ≤ 1 / 4 ∧ MM ι * b ≤ 1 / 2
    swap
    · refine (triv T).trans ?_
      have h1 : (2 * MM ι + 4) * b ≤ DD ι * b := by gcongr
      have h2 : 0 ≤ MM ι * b := by positivity
      rcases not_and_or.1 hsmall with h | h <;> push Not at h <;> nlinarith
    obtain ⟨hb4, hMb⟩ := hsmall
    set ε := MM ι * b with hε
    have hε0 : 0 < ε := by positivity
    set θ₀ := Real.arcsin ε with hθ₀
    have hsin : Real.sin θ₀ = ε := Real.sin_arcsin (by linarith) (by linarith)
    have hθ0 : 0 < θ₀ := Real.arcsin_pos.2 hε0
    have hθ1 : θ₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have hcos : 1 / 2 ≤ Real.cos θ₀ := by
      have h1 : 0 ≤ Real.cos θ₀ := Real.cos_arcsin_nonneg _
      rw [hsin] at hcs
      nlinarith
    -- individual summands are small
    have hi3 : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ b := fun i hi =>
      (Finset.single_le_sum (f := fun i => ∫ ω, ‖X i ω‖ ^ 3 ∂P)
        (fun i _ => integral_nonneg fun ω => by positivity) hi).trans hβ
    have pX : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
      fun i => Measure.isProbabilityMeasure_map (hXm i).aemeasurable
    have m3 : ∀ i ∈ s, Integrable (fun x => ‖x‖ ^ 3) (P.map (X i)) := fun i hi =>
      (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).2 (h3 i hi)
    have m2 : ∀ i ∈ s, Integrable (fun x => ‖x‖ ^ 2) (P.map (X i)) := fun i hi =>
      int_sq_of_cube (m3 i hi)
    have hσ : ∀ i ∈ s, ∀ t : E ι, ∫ x, ⟪x, t⟫ ^ 2 ∂(P.map (X i)) ≤ 1 / 2 * ‖t‖ ^ 2 := by
      intro i hi t
      have a1 : ∫ x, ⟪x, t⟫ ^ 2 ∂(P.map (X i)) ≤ ∫ x, (1 / 4 + ‖x‖ ^ 3) * ‖t‖ ^ 2 ∂(P.map (X i)) := by
        refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
          (((integrable_const _).add (m3 i hi)).mul_const _) (.of_forall fun x => ?_)
        simp only
        have b1 : ⟪x, t⟫ ^ 2 ≤ (‖x‖ * ‖t‖) ^ 2 := by
          rw [← sq_abs]; gcongr; exact abs_real_inner_le_norm x t
        have b2 : ‖x‖ ^ 2 ≤ 1 / 4 + ‖x‖ ^ 3 := by
          have := norm_nonneg x
          nlinarith [mul_nonneg this (sq_nonneg (‖x‖ - 1 / 2)), sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ - 2 / 3),
            mul_nonneg this (sq_nonneg (‖x‖ - 2 / 3))]
        calc _ ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := by rw [← mul_pow]; exact b1
          _ ≤ _ := by gcongr
      refine a1.trans ?_
      have e : ∫ x, ‖x‖ ^ 3 ∂(P.map (X i)) = ∫ ω, ‖X i ω‖ ^ 3 ∂P :=
        integral_map (hXm i).aemeasurable (by fun_prop)
      rw [integral_mul_const, integral_add (integrable_const _) (m3 i hi), e]
      simp only [integral_const, probReal_univ, one_smul]
      have := hi3 i hi
      gcongr
      linarith
    -- the bound for the leave-one-out sums
    have hP : ∀ c τ : ℝ, 0 < c → c ≤ 1 → 0 < τ → c ^ 2 + τ ^ 2 = 1 →
        ∀ T : Set (E ι × ℝ), Good T →
        ∀ i ∈ s, ∀ u a b', |P3 (fun v => ∫ y, ind (hs T 0) (c • y + v)
          ∂(P.map (fun ω => ∑ j ∈ s.erase i, X j ω))) τ u a b'| ≤
          (C3 ι * (DD ι * (3 * b) + 3 * τ ^ 3)) * (‖a‖ ^ 2 * ‖b'‖) := by
      intro c τ hc0 hc1 hτ hcτ T hT i hi u a b'
      have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
      obtain ⟨L, hL1, hL2⟩ := exists_sqrt (m2 i hi) 1 1 (fun t => by
        have := hσ i hi t; nlinarith [sq_nonneg ‖t‖])
      obtain ⟨R, hR1, hR2⟩ := exists_sqrt (m2 i hi) (1 / 2) (c ^ 2) (fun t => by
        have h1 := hσ i hi t
        have h2 : 0 ≤ ∫ x, ⟪x, t⟫ ^ 2 ∂(P.map (X i)) := integral_nonneg fun x => sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hc2 h2])
      have hLlow : ∀ t, 1 / 2 * ‖t‖ ^ 2 ≤ ‖L t‖ ^ 2 := by
        intro t; rw [hL2]; have := hσ i hi t; linarith
      have hLinj : Function.Injective L := by
        intro x y hxy
        have h1 := hLlow (x - y)
        rw [map_sub, hxy, sub_self, norm_zero] at h1
        have h2 : ‖x - y‖ ^ 2 ≤ 0 := by linarith
        have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y), sq_nonneg ‖x - y‖]
        exact sub_eq_zero.1 (norm_eq_zero.1 h3)
      set e := LinearEquiv.ofInjectiveEndo (L : E ι →ₗ[ℝ] E ι) hLinj with he
      set K : E ι →L[ℝ] E ι := LinearMap.toContinuousLinearMap (e.symm : E ι →ₗ[ℝ] E ι) with hK
      have hLK : ∀ x, L (K x) = x := by
        intro x
        have := e.apply_symm_apply x
        exact this
      have hKn : ∀ x, ‖K x‖ ^ 3 ≤ 3 * ‖x‖ ^ 3 := by
        intro x
        have h1 := hLlow (K x)
        rw [hLK] at h1
        have a0 := norm_nonneg x
        have b0 := norm_nonneg (K x)
        have h2 : ‖K x‖ ≤ 36 / 25 * ‖x‖ := le_of_not_gt fun h => by nlinarith
        calc ‖K x‖ ^ 3 ≤ (36 / 25 * ‖x‖) ^ 3 := by gcongr
          _ ≤ 3 * ‖x‖ ^ 3 := by rw [mul_pow]; gcongr; norm_num
      have hKm : Measurable K := K.continuous.measurable
      have hsumb : ∑ j ∈ s.erase i, ∫ ω, ‖K (X j ω)‖ ^ 3 ∂P ≤ 3 * b := by
        have h1 : ∀ j ∈ s.erase i, ∫ ω, ‖K (X j ω)‖ ^ 3 ∂P ≤ 3 * ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
          intro j hj
          rw [← integral_const_mul]
          exact integral_mono_of_nonneg (.of_forall fun ω => by positivity)
            ((h3 j (Finset.mem_of_mem_erase hj)).const_mul 3) (.of_forall fun ω => hKn _)
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.mul_sum]
        have h2 : ∑ j ∈ s.erase i, ∫ ω, ‖X j ω‖ ^ 3 ∂P ≤ ∑ j ∈ s, ∫ ω, ‖X j ω‖ ^ 3 ∂P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ => integral_nonneg fun ω => by positivity
        linarith
      have IH := ih (fun j ω => K (X j ω)) (s.erase i) (by rw [Finset.card_erase_of_mem hi, hcard]; rfl)
        (fun j => hKm.comp (hXm j)) (hind.comp (fun _ => K) fun _ => hKm)
        (fun j hj => ((h3 j (Finset.mem_of_mem_erase hj)).const_mul 3).mono'
          (((hKm.comp (hXm j)).norm.pow_const 3).aestronglyMeasurable) (.of_forall fun ω => by
            rw [Real.norm_of_nonneg (by positivity)]; exact hKn _))
        (fun j hj a => by
          have h1 : ∀ x, ⟪K x, a⟫ = ⟪x, K a⟫ := fun x => by
            conv_lhs => rw [← hLK a]
            rw [← hL1, hLK]
          simp_rw [h1]
          exact hmean j (Finset.mem_of_mem_erase hj) _)
        (fun a => by
          have h1 : ∀ x, ⟪K x, a⟫ = ⟪x, K a⟫ := fun x => by
            conv_lhs => rw [← hLK a]
            rw [← hL1, hLK]
          simp_rw [h1]
          have h2 := hcov (K a)
          rw [← Finset.add_sum_erase s _ hi] at h2
          have h4 := hL2 (K a)
          rw [hLK] at h4
          have h5 : ∫ x, ⟪x, K a⟫ ^ 2 ∂(P.map (X i)) = ∫ ω, ⟪X i ω, K a⟫ ^ 2 ∂P :=
            integral_map (hXm i).aemeasurable (by fun_prop)
          rw [h5] at h4
          linarith) (3 * b) (by positivity) hsumb
      have pT := pS (s.erase i)
      refine P3_main (ind_meas (hs_meas T 0)) (ind_le _) L R hL1 hR1 hτ (fun t => ?_) (fun v => ?_)
        u a b'
      · rw [hL2, hR2]
        have : τ ^ 2 = 1 - c ^ 2 := by linarith
        rw [this]; ring
      · set T2 : Set (E ι × ℝ) := (fun p => (L p.1, (p.2 - ⟪p.1, v⟫) / c)) '' T with hT2
        have g2 : Good T2 := by
          rintro _ ⟨p, hp, rfl⟩
          simp only
          intro h0
          exact hT p hp (hLinj (by rw [h0, map_zero]))
        have e1 : (fun y => c • L y + v) ⁻¹' (hs T 0) = hs T2 0 :=
          hs_image T 0 (fun p => L p.1) (fun p => (p.2 - ⟪p.1, v⟫) / c) fun p _ y => by
            rw [inner_add_right, inner_smul_right, hL1, le_div_iff₀ hc0]
            constructor <;> intro h <;> nlinarith
        have e2 : (fun y => c • y + v) ⁻¹' (hs T 0) = K ⁻¹' (hs T2 0) := by
          rw [← e1]; ext y; simp only [mem_preimage, hLK]
        have e3 : (P.map (fun ω => ∑ j ∈ s.erase i, X j ω)).map K =
            P.map (fun ω => ∑ j ∈ s.erase i, K (X j ω)) := by
          rw [Measure.map_map hKm (hSm _)]
          congr 1
          funext ω
          simp [map_sum]
        rw [ind_int (hs_meas _ _) (by fun_prop), ind_int (hs_meas _ _) (by fun_prop), e1, e2,
          ← map_measureReal_apply hKm (hs_meas _ _), e3]
        exact IH T2 g2
    -- smoothed comparison
    set A := 2 * C3 ι * b * (3 + DD ι * (3 * b) / ε) with hA
    have hsm : ∀ T, Good T → |∫ x, ∫ z, ind (hs T 0) (Real.cos θ₀ • x + Real.sin θ₀ • z)
        ∂(stdGaussian (E ι)) ∂(P.map (fun ω => ∑ i ∈ s, X i ω)) -
        (stdGaussian (E ι)).real (hs T 0)| ≤ A := by
      intro T hT
      have h1 := path hXm hind s h3 hmean hcov (ind_meas (hs_meas T 0)) (ind_le _) hθ0 hθ1
        (δ := DD ι * (3 * b)) (by positivity) (fun c τ a1 a2 a3 a4 => hP c τ a1 a2 a3 a4 T hT)
      have h2 : ∫ z, ind (hs T 0) z ∂(stdGaussian (E ι)) = (stdGaussian (E ι)).real (hs T 0) :=
        ind_int (φ := id) (hs_meas T 0) measurable_id
      rw [h2, hsin] at h1
      rw [hsin]
      refine h1.trans ?_
      rw [hA]
      have : 0 ≤ DD ι * (3 * b) / ε := by positivity
      gcongr
    -- supremum
    set G : Set ℝ := {r | ∃ T, Good T ∧ r = |(P.map (fun ω => ∑ i ∈ s, X i ω)).real (hs T 0) -
        (stdGaussian (E ι)).real (hs T 0)|} with hG
    have hGb : BddAbove G := ⟨1, by rintro _ ⟨T, _, rfl⟩; exact triv T⟩
    have hGn : G.Nonempty := ⟨_, ∅, fun p hp => hp.elim, rfl⟩
    have hle : ∀ T, Good T → |(P.map (fun ω => ∑ i ∈ s, X i ω)).real (hs T 0) -
        (stdGaussian (E ι)).real (hs T 0)| ≤ sSup G := fun T hT => le_csSup hGb ⟨T, hT, rfl⟩
    have pSs := pS s
    have hsup : sSup G ≤ 4 / 3 * A + sSup G / 3 + CB ι * (4 * ε * RR ι) := by
      refine csSup_le hGn ?_
      rintro _ ⟨T, hT, rfl⟩
      have := desmooth (ν := P.map (fun ω => ∑ i ∈ s, X i ω)) (by rw [hsin]; exact hε0) hcos hcs hle
        hsm hT
      rw [hsin] at this
      exact this
    refine (hle T hT).trans ?_
    have hAv : A ≤ 6 * C3 ι * b + DD ι * b / 4 := by
      have h1 : DD ι * (3 * b) / ε = 3 * DD ι / MM ι := by
        rw [hε]; field_simp
      rw [hA, h1]
      have h2 : 24 * C3 ι / MM ι ≤ 1 := by
        rw [div_le_one (by linarith)]; unfold MM; linarith
      have h3 : 2 * C3 ι * b * (3 * DD ι / MM ι) = 24 * C3 ι / MM ι * (DD ι * b / 4) := by ring
      have h4 : 24 * C3 ι / MM ι * (DD ι * b / 4) ≤ 1 * (DD ι * b / 4) := by gcongr
      calc _ = 6 * C3 ι * b + 2 * C3 ι * b * (3 * DD ι / MM ι) := by ring
        _ ≤ _ := by rw [h3]; linarith
    have hfin : 12 * C3 ι * b + 3 / 2 * (CB ι * (4 * ε * RR ι)) ≤ DD ι * b / 2 := by
      have : DD ι * b / 2 - (12 * C3 ι * b + 3 / 2 * (CB ι * (4 * ε * RR ι))) =
          (18 * CB ι * RR ι * MM ι + MM ι + 2) * b := by
        rw [hε]; unfold DD; ring
      have h2 : 0 ≤ (18 * CB ι * RR ι * MM ι + MM ι + 2) * b := by positivity
      linarith
    linarith
end induct

open OMA.S_mo_344527_c2
open scoped MatrixOrder
open scoped Matrix

/-- the vector of entries of a matrix -/
noncomputable def vec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : E (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => M p.1 p.2

lemma ofEntries_vec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ofEntries (vec M) = M := by
  ext i j; simp [ofEntries, vec]

/-- half-spaces cutting out the ball of radius `t` of the operator norm -/
def TT (d : ℕ) (t : ℝ) : Set (E (Fin d × Fin d) × ℝ) :=
  {p | ∃ u v : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ v ≠ 0 ∧
    p = (WithLp.toLp 2 fun q : Fin d × Fin d => u q.1 * v q.2, t * (‖u‖ * ‖v‖))}

lemma TT_good (d : ℕ) (t : ℝ) : Good (TT d t) := by
  rintro _ ⟨u, v, hu, hv, rfl⟩ h0
  have h1 : ∃ i, u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (by ext i; simpa using hc i)
  have h2 : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (by ext i; simpa using hc i)
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have h3 := congrArg (fun w : E (Fin d × Fin d) => w (i, j)) h0
  simp at h3
  rcases h3 with h3 | h3
  · exact hi h3
  · exact hj h3

lemma inner_uv {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (x : E (Fin d × Fin d)) :
    ⟪(WithLp.toLp 2 fun q : Fin d × Fin d => u q.1 * v q.2 : E (Fin d × Fin d)), x⟫ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (ofEntries x) v⟫ := by
  rw [Matrix.inner_toEuclideanCLM, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ofEntries, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring

lemma ball_eq {d : ℕ} (hd : 0 < d) (t : ℝ) :
    {x : E (Fin d × Fin d) | opNorm (ofEntries x) ≤ t} = hs (TT d t) 0 := by
  ext x
  simp only [hs, mem_ofPred_eq, zero_mul, add_zero]
  constructor
  · rintro h _ ⟨u, v, _, _, rfl⟩
    simp only
    rw [inner_uv]
    refine (real_inner_le_norm _ _).trans ?_
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ofEntries x) v‖ ≤ t * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans (by gcongr; exact h)
    calc _ ≤ ‖u‖ * (t * ‖v‖) := by gcongr
      _ = _ := by ring
  · intro h
    have h' : ∀ u v : EuclideanSpace ℝ (Fin d), u ≠ 0 → v ≠ 0 →
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (ofEntries x) v⟫ ≤ t * (‖u‖ * ‖v‖) := by
      intro u v hu hv
      rw [← inner_uv]
      exact h _ ⟨u, v, hu, hv, rfl⟩
    have ht : 0 ≤ t := by
      set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 with he
      have hen : ‖e‖ = 1 := by simp [he]
      have he0 : e ≠ 0 := by rw [← norm_ne_zero_iff, hen]; exact one_ne_zero
      have a1 := h' e e he0 he0
      have a2 := h' (-e) e (neg_ne_zero.2 he0) he0
      rw [inner_neg_left, norm_neg] at a2
      rw [hen] at a1 a2
      linarith
    unfold opNorm
    refine ContinuousLinearMap.opNorm_le_bound _ ht fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    by_cases hu : Matrix.toEuclideanCLM (𝕜 := ℝ) (ofEntries x) v = 0
    · rw [hu, norm_zero]; positivity
    have a1 := h' _ v hu hv
    rw [real_inner_self_eq_norm_sq] at a1
    have a2 : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ofEntries x) v‖ := norm_pos_iff.2 hu
    refine le_of_mul_le_mul_left ?_ a2
    nlinarith

lemma opNorm_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin d) (Fin d) ℝ) :
    c * opNorm M = opNorm (c • M) := by
  unfold opNorm
  rw [map_smul, norm_smul, Real.norm_of_nonneg hc]

lemma exists_inv {ι : Type} [Fintype ι] {L : E ι →L[ℝ] E ι} (hL : Function.Injective L) :
    ∃ K : E ι →L[ℝ] E ι, ∀ x, L (K x) = x := by
  set e := LinearEquiv.ofInjectiveEndo (L : E ι →ₗ[ℝ] E ι) hL
  exact ⟨LinearMap.toContinuousLinearMap (e.symm : E ι →ₗ[ℝ] E ι), fun x => e.apply_symm_apply x⟩

lemma final (d : ℕ) (hd : 0 < d) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hAm : ∀ i, Measurable (A i)) (hind : iIndepFun A P)
    (h3 : ∀ i p q, MemLp (fun ω => A i ω p q) 3 P)
    (hmean : ∀ i p q, ∫ ω, A i ω p q ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) p q)
    (hV : (covMatrix P A).PosDef) (t : ℝ) :
    |P.real {ω | √(n : ℝ) * opNorm (average A ω - 1) ≤ t} -
      (multivariateGaussian 0 (covMatrix P A)).real {g | opNorm (ofEntries g) ≤ t}| ≤
    DD (Fin d × Fin d) / √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, ∫ ω, whitenedNorm (covMatrix P A) (A i ω - 1) ^ 3 ∂P) := by
  have hne : Nonempty (Fin d × Fin d) := ⟨(⟨0, hd⟩, ⟨0, hd⟩)⟩
  set V := covMatrix P A with hVdef
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exfalso
      have h1 := hV.diag_pos (i := (⟨0, hd⟩, ⟨0, hd⟩))
      simp [hVdef, covMatrix] at h1
    · exact h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  -- whitening
  set L : E (Fin d × Fin d) →L[ℝ] E (Fin d × Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) with hL
  obtain ⟨hL1, hL2⟩ := sqrt_props hV.posSemidef
  rw [← hL] at hL1 hL2
  have hLinj : Function.Injective L := by
    intro x y hxy
    by_contra hne'
    have h1 : (x - y : E (Fin d × Fin d)) ≠ 0 := sub_ne_zero.2 hne'
    have h2 := hV.dotProduct_mulVec_pos (x := (x - y : E (Fin d × Fin d)).ofLp)
      (fun h => h1 (by ext i; simpa using congrFun h i))
    rw [star_trivial, ← hL2, map_sub, hxy, sub_self] at h2
    simp at h2
  obtain ⟨K, hLK⟩ := exists_inv hLinj
  have hKL : ∀ x, K (L x) = x := fun x => hLinj (hLK _)
  have hK1 : ∀ x a, ⟪K x, a⟫ = ⟪x, K a⟫ := fun x a => by
    conv_lhs => rw [← hLK a]
    rw [← hL1, hLK]
  have hKm : Measurable K := K.continuous.measurable
  -- whitened norm
  have hwn : ∀ M : Matrix (Fin d) (Fin d) ℝ, whitenedNorm V M = ‖K (vec M)‖ := by
    intro M
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).1 hV.isUnit
    set y : E (Fin d × Fin d) := WithLp.toLp 2 (V⁻¹ *ᵥ (vec M).ofLp) with hy
    have h1 : V *ᵥ y.ofLp = (vec M).ofLp := by
      rw [hy]
      simp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h2 : L (L y) = vec M := by
      refine ext_inner_left ℝ fun z => ?_
      have e1 : ∀ z w : E (Fin d × Fin d), ⟪z, L (L w)⟫ = z.ofLp ⬝ᵥ V *ᵥ w.ofLp := by
        intro z w
        have hpol : ∀ a b : E (Fin d × Fin d), ⟪L a, L b⟫ = (‖L (a + b)‖ ^ 2 - ‖L (a - b)‖ ^ 2) / 4 := by
          intro a b
          rw [map_add, map_sub, @norm_add_sq_real, @norm_sub_sq_real]; ring
        have hsym : w.ofLp ⬝ᵥ V *ᵥ z.ofLp = z.ofLp ⬝ᵥ V *ᵥ w.ofLp := by
          have := hV.isHermitian.eq
          rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, this, dotProduct_comm]
        rw [← hL1, hpol, hL2, hL2]
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
          dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hsym]
        ring
      rw [e1, h1]
      rw [PiLp.inner_apply]
      simp [dotProduct, mul_comm]
    have h3 : K (vec M) = L y := by rw [← h2, hKL]
    rw [h3, whitenedNorm, ← Real.sqrt_sq (norm_nonneg (L y)), hL2, h1]
    congr 1
    rw [dotProduct_comm]
    rfl
  -- the whitened summands
  set X : Fin n → Ω → E (Fin d × Fin d) := fun i ω => (√(n : ℝ))⁻¹ • K (vec (A i ω - 1)) with hX
  have hvm : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => vec (M - 1)) := by
    unfold vec
    refine (by fun_prop : Measurable (WithLp.toLp 2 : (Fin d × Fin d → ℝ) → E (Fin d × Fin d))).comp ?_
    refine measurable_pi_lambda _ fun p => ?_
    have h1 : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M p.1 p.2 :=
      (measurable_pi_apply p.2).comp (measurable_pi_apply (X := fun _ : Fin d => Fin d → ℝ) p.1)
    exact h1.sub_const _
  have hgm : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => (√(n : ℝ))⁻¹ • K (vec (M - 1)) :=
    (hKm.comp hvm).const_smul (√(n : ℝ))⁻¹
  have hXm : ∀ i, Measurable (X i) := fun i => hgm.comp (hAm i)
  have hXi : iIndepFun X P := hind.comp (fun _ M => (√(n : ℝ))⁻¹ • K (vec (M - 1))) fun _ => hgm
  have hcoord : ∀ i (p : Fin d × Fin d), MemLp (fun ω => vec (A i ω - 1) p) 3 P := by
    intro i p
    exact (h3 i p.1 p.2).sub (memLp_const _)
  have hvec : ∀ i, MemLp (fun ω => vec (A i ω - 1)) 3 P := by
    intro i
    have h1 : (fun ω => vec (A i ω - 1)) = fun ω => ∑ p : Fin d × Fin d,
        (vec (A i ω - 1) p) • (EuclideanSpace.single p (1 : ℝ) : E (Fin d × Fin d)) := by
      funext ω
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    refine memLp_finsetSum _ fun p _ => ?_
    exact ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single p (1 : ℝ) : E (Fin d × Fin d))).comp_memLp' (hcoord i p))
  have hX3 : ∀ i, MemLp (X i) 3 P := fun i => (K.comp_memLp' (hvec i)).const_smul (√(n : ℝ))⁻¹
  have hXc : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := by
    intro i
    have := (hX3 i).integrable_norm_pow (by norm_num)
    simpa using this
  have hinner : ∀ i ω a, ⟪X i ω, a⟫ = (√(n : ℝ))⁻¹ * ∑ p, vec (A i ω - 1) p * K a p := by
    intro i ω a
    simp only [hX]
    rw [inner_smul_left, hK1, PiLp.inner_apply]
    simp [mul_comm]
  have hXmean : ∀ i ∈ Finset.univ, ∀ a, ∫ ω, ⟪X i ω, a⟫ ∂P = 0 := by
    intro i _ a
    simp_rw [hinner]
    rw [integral_const_mul, integral_finsetSum]
    · rw [Finset.sum_eq_zero, mul_zero]
      intro p _
      rw [integral_mul_const]
      have h1 : ∫ ω, vec (A i ω - 1) p ∂P = 0 := by
        have h2 : ∀ ω, vec (A i ω - 1) p = A i ω p.1 p.2 - (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 :=
          fun ω => rfl
        simp_rw [h2]
        rw [integral_sub ((h3 i p.1 p.2).integrable (by norm_num)) (integrable_const _), hmean]
        simp
      rw [h1, zero_mul]
    · intro p _
      exact ((hcoord i p).integrable (by norm_num)).mul_const _
  have hXcov : ∀ a, ∑ i ∈ Finset.univ, ∫ ω, ⟪X i ω, a⟫ ^ 2 ∂P = ‖a‖ ^ 2 := by
    intro a
    have hpp : ∀ i (p q : Fin d × Fin d), Integrable (fun ω => vec (A i ω - 1) p * vec (A i ω - 1) q) P := by
      intro i p q
      exact ((hcoord i p).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_mul
        ((hcoord i q).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
    have e1 : ∀ i, ∫ ω, ⟪X i ω, a⟫ ^ 2 ∂P = ∑ p, ∑ q, K a p * K a q * ((n : ℝ)⁻¹ *
        ∫ ω, vec (A i ω - 1) p * vec (A i ω - 1) q ∂P) := by
      intro i
      have e2 : ∀ ω, ⟪X i ω, a⟫ ^ 2 = ∑ p, ∑ q, (K a p * K a q * (n : ℝ)⁻¹) *
          (vec (A i ω - 1) p * vec (A i ω - 1) q) := by
        intro ω
        rw [hinner, mul_pow, inv_pow, hsn2, sq (∑ p, _), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      simp_rw [e2]
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hpp i p q).const_mul _]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => (hpp i p q).const_mul _]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i]
    have e3 : ‖a‖ ^ 2 = (K a).ofLp ⬝ᵥ V *ᵥ (K a).ofLp := by rw [← hL2, hLK]
    rw [e3, Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have e4 : V p q = (n : ℝ)⁻¹ * ∑ i, ∫ ω, vec (A i ω - 1) p * vec (A i ω - 1) q ∂P := rfl
    rw [e4]; ring
  -- transport of the sets
  set T2 : Set (E (Fin d × Fin d) × ℝ) := (fun p => (L p.1, p.2)) '' TT d t with hT2
  have gT2 : Good T2 := by
    rintro _ ⟨p, hp, rfl⟩ h0
    exact TT_good d t p hp (hLinj (by rw [map_zero]; exact h0))
  have hpre : (fun y => L y) ⁻¹' (hs (TT d t) 0) = hs T2 0 :=
    hs_image _ 0 (fun p => L p.1) (fun p => p.2) fun p _ y => by
      rw [zero_mul, add_zero, hL1]
  have hsum : ∀ ω, L (∑ i, X i ω) = vec (√(n : ℝ) • (average A ω - 1)) := by
    intro ω
    have h1 : ∀ i, L (X i ω) = (√(n : ℝ))⁻¹ • vec (A i ω - 1) := by
      intro i; simp only [hX]; rw [map_smul, hLK]
    rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum]
    ext p
    simp only [vec, OMA.S_mo_344527_c2.average, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
      have e : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
      rw [inv_eq_one_div, div_eq_iff hsn.ne', mul_assoc, mul_comm (n : ℝ)⁻¹, ← mul_assoc, e,
        mul_inv_cancel₀ hn0.ne']
    rw [h2]; field_simp
  have hSm : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => hXm i
  have hev : {ω | √(n : ℝ) * opNorm (average A ω - 1) ≤ t} = (fun ω => ∑ i, X i ω) ⁻¹' (hs T2 0) := by
    ext ω
    rw [← hpre, ← ball_eq hd]
    simp only [mem_preimage, mem_ofPred_eq]
    rw [hsum, ofEntries_vec, opNorm_smul hsn.le]
  have hG : (multivariateGaussian 0 V).real {g | opNorm (ofEntries g) ≤ t} =
      (stdGaussian (E (Fin d × Fin d))).real (hs T2 0) := by
    rw [ball_eq hd, multivariateGaussian, map_measureReal_apply (by fun_prop) (hs_meas _ _), ← hpre]
    simp only [zero_add]; rfl
  have hE : ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P = 1 / √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, ∫ ω, whitenedNorm V (A i ω - 1) ^ 3 ∂P) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [hX]
    rw [hwn, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    have : (√(n : ℝ))⁻¹ ^ 3 = 1 / √(n : ℝ) * (n : ℝ)⁻¹ := by
      rw [pow_succ', inv_pow, hsn2, one_div]
    rw [this]; ring
  rw [hev, hG, ← map_measureReal_apply hSm (hs_meas _ _)]
  have hE0 : 0 ≤ ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
  have hfin : ∀ η : ℝ, 0 < η → |(P.map (fun ω => ∑ i, X i ω)).real (hs T2 0) -
      (stdGaussian (E (Fin d × Fin d))).real (hs T2 0)| ≤
      DD (Fin d × Fin d) * ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P + DD (Fin d × Fin d) * η := by
    intro η hη
    rw [← mul_add]
    exact core n X Finset.univ (by simp) hXm hXi (fun i _ => hXc i) hXmean hXcov _ (by linarith)
      (by linarith) T2 gT2
  have hlim : Filter.Tendsto (fun η : ℝ => DD (Fin d × Fin d) * ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P +
      DD (Fin d × Fin d) * η) (𝓝[>] 0) (𝓝 (DD (Fin d × Fin d) * ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P +
      DD (Fin d × Fin d) * 0)) :=
    ((by fun_prop : Continuous fun η : ℝ => DD (Fin d × Fin d) * ∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂P +
      DD (Fin d × Fin d) * η).tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => hfin η hη)
  rw [mul_zero, add_zero, hE] at h4
  refine h4.trans (le_of_eq ?_)
  ring

end BE

theorem OMA.solution : type_of% @OMA.S_mo_344527_c2.main := by
  intro d hd
  refine ⟨BE.DD (Fin d × Fin d), ?_⟩
  intro n Ω _ P _ A hAm hind h3 hmean hV t
  exact BE.final d hd n P A hAm hind h3 hmean hV t
