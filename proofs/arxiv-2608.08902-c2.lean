import OMAStatements.S_arxiv_2608_08902_c2
import Mathlib

/-!
Proof of arxiv-2608.08902-c2. Source of the statement and of the strategy: M. C. N. Cheng, I. Coman,
V. Fantini, C. Rella, Modular resurgent structures for vectors, https://arxiv.org/abs/2608.08902
(median resummation of the Eichler integrals of unary theta series).

Route taken here. The Borel transform is an even quotient of hyperbolic functions in the variable
`i y`, where `y ^ 2` is a multiple of the Borel variable. Summing the geometric series
`∑ ω(n) exp (i n y)` over residue classes gives that quotient, and the two lateral rays together
carry the full Gaussian integral `exp (n ^ 2 X)` of each term (proved by a differential equation in
`n`, which replaces the rotation of the contour). Dominated convergence exchanges sum and integral,
so the average of the two lateral sums is the Eichler integral. The asymptotic expansion then
follows from Watson's lemma on the two rays, and the Stokes constants from a local computation.
-/

open Complex Filter Topology MeasureTheory Set OMA.S_arxiv_2608_08902_c2

namespace MR





lemma gi (β z : ℂ) (hβ : 0 < β.re) :
    IntegrableOn (fun u : ℝ => cexp (-β * u ^ 2 + z * u)) (Ioi 0) := by
  have := integrable_cexp_quadratic (b := β) hβ z 0
  simpa using this.integrableOn

lemma gdom (β : ℂ) (hβ : 0 < β.re) (M C : ℝ) (f : ℝ → ℂ) (hf : ContinuousOn f (Ioi 0))
    (hb : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ C * Real.exp (M * u)) :
    IntegrableOn (fun u : ℝ => cexp (-β * u ^ 2) * f u) (Ioi 0) := by
  have h := ((gi β M hβ).norm).const_mul C
  refine Integrable.mono' h ?_ ?_
  · exact ((by fun_prop : Continuous fun u : ℝ => cexp (-β * u ^ 2)).continuousOn.mul
      hf).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, exp_add, norm_mul, ← ofReal_mul, norm_exp_ofReal]
    nlinarith [mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg (cexp (-β * u ^ 2)))]

lemma giu (β z : ℂ) (hβ : 0 < β.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-β * u ^ 2 + z * u)) (Ioi 0) := by
  have h := gdom β hβ (1 + z.re) 1 (fun u : ℝ => (u : ℂ) * cexp (z * u))
    (by fun_prop) (by
      intro u hu
      rw [norm_mul, norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos hu, one_mul, add_mul,
        Real.exp_add]
      have : (z * u).re = z.re * u := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 * u)])
        (Real.exp_pos _).le)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [exp_add]; ring

lemma byparts (β z : ℂ) (hβ : 0 < β.re) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-β * u ^ 2 + z * u)) =
      (1 + z * ∫ u in Ioi (0 : ℝ), cexp (-β * u ^ 2 + z * u)) / (2 * β) := by
  have h1 := gi β z hβ
  have h2 := giu β z hβ
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => cexp (-β * u ^ 2 + z * u))
      (-2 * β * ((u : ℂ) * cexp (-β * u ^ 2 + z * u)) + z * cexp (-β * u ^ 2 + z * u)) u := by
    intro u
    have h : HasDerivAt (fun u : ℂ => cexp (-β * u ^ 2 + z * u))
        (cexp (-β * u ^ 2 + z * u) * (-β * (2 * u) + z)) (u : ℂ) := by
      have e1 : HasDerivAt (fun u : ℂ => -β * u ^ 2 + z * u) (-β * (2 * u) + z) (u : ℂ) := by
        have a1 := ((hasDerivAt_pow 2 (u : ℂ)).const_mul (-β)).fun_add
          ((hasDerivAt_id' (u : ℂ)).const_mul z)
        refine a1.congr_deriv ?_
        simp
      exact e1.cexp
    exact h.comp_ofReal.congr_deriv (by ring)
  have hi : IntegrableOn (fun u : ℝ => -2 * β * ((u : ℂ) * cexp (-β * u ^ 2 + z * u)) +
      z * cexp (-β * u ^ 2 + z * u)) (Ioi 0) := (h2.const_mul _).add (h1.const_mul _)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ => hd u) hi h1
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi ht
  rw [integral_add (h2.const_mul _) (h1.const_mul _), integral_const_mul,
    integral_const_mul] at this
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, exp_zero] at this
  generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-β * u ^ 2 + z * u)) = A at this ⊢
  generalize (∫ u in Ioi (0 : ℝ), cexp (-β * u ^ 2 + z * u)) = D at this ⊢
  field_simp
  linear_combination -this

lemma dparam (β z : ℂ) (hβ : 0 < β.re) (a : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ u in Ioi (0 : ℝ), cexp (-β * u ^ 2 + (a * z) * u))
      (z * ∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-β * u ^ 2 + (a * z) * u)) a := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (s := Metric.ball a 1) (F := fun (a : ℝ) (u : ℝ) => cexp (-β * u ^ 2 + (a * z) * u))
    (F' := fun (a : ℝ) (u : ℝ) => z * ((u : ℂ) * cexp (-β * u ^ 2 + (a * z) * u)))
    (bound := fun u : ℝ => ‖z‖ * ‖(u : ℂ) * cexp (-β * u ^ 2 + (((|a| + 1) * ‖z‖ : ℝ) : ℂ) * u)‖)
    (x₀ := a) (Metric.ball_mem_nhds a one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · rwa [integral_const_mul] at this
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous fun u : ℝ =>
      cexp (-β * u ^ 2 + (x * z) * u)).aestronglyMeasurable
  · exact gi β _ hβ
  · exact (by fun_prop : Continuous fun u : ℝ =>
      z * ((u : ℂ) * cexp (-β * u ^ 2 + (a * z) * u))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
    rw [norm_mul, norm_mul, norm_mul, exp_add, exp_add, norm_mul, norm_mul]
    gcongr
    rw [norm_exp, ← ofReal_mul, norm_exp_ofReal]
    apply Real.exp_le_exp.2
    have h1 : |x| ≤ |a| + 1 := by
      have := abs_sub_abs_le_abs_sub x a
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    have h2 : ((x : ℂ) * z * u).re = (x * z.re) * u := by simp [mul_re]
    rw [h2]
    have hu' : (0 : ℝ) < u := hu
    apply mul_le_mul_of_nonneg_right _ hu'.le
    calc x * z.re ≤ |x * z.re| := le_abs_self _
      _ = |x| * |z.re| := abs_mul _ _
      _ ≤ _ := mul_le_mul h1 (abs_re_le_norm z) (abs_nonneg _) (by positivity)
  · exact ((giu β _ hβ).norm).const_mul _
  · filter_upwards with u x _
    have h : HasDerivAt (fun x : ℂ => cexp (-β * u ^ 2 + (x * z) * u))
        (cexp (-β * u ^ 2 + (x * z) * u) * (z * u)) (x : ℂ) := by
      have e1 : HasDerivAt (fun x : ℂ => -β * u ^ 2 + (x * z) * u) (z * u) (x : ℂ) := by
        have a1 := (((hasDerivAt_id' (x : ℂ)).mul_const z).mul_const (u : ℂ)).const_add
          (-β * (u : ℂ) ^ 2)
        refine a1.congr_deriv ?_
        simp
      exact e1.cexp
    exact h.comp_ofReal.congr_deriv (by ring)

/-- the two rays together give the full Gaussian -/
lemma gaussF (l1 l2 z1 z2 b1 b2 X : ℂ) (h1 : 0 < b1.re) (h2 : 0 < b2.re)
    (hz1 : z1 ^ 2 = 4 * b1 * X) (hz2 : z2 ^ 2 = 4 * b2 * X)
    (hs : l1 * z1 / b1 + l2 * z2 / b2 = 0) (a : ℝ) :
    l1 * (∫ u in Ioi (0 : ℝ), cexp (-b1 * u ^ 2 + (a * z1) * u)) +
      l2 * (∫ u in Ioi (0 : ℝ), cexp (-b2 * u ^ 2 + (a * z2) * u)) =
    (l1 * ((Real.pi / b1) ^ (1 / 2 : ℂ) / 2) + l2 * ((Real.pi / b2) ^ (1 / 2 : ℂ) / 2)) *
      cexp (a ^ 2 * X) := by
  have hb1 : b1 ≠ 0 := by rintro rfl; simp at h1
  have hb2 : b2 ≠ 0 := by rintro rfl; simp at h2
  set F : ℝ → ℂ := fun a => l1 * (∫ u in Ioi (0 : ℝ), cexp (-b1 * u ^ 2 + (a * z1) * u)) +
      l2 * (∫ u in Ioi (0 : ℝ), cexp (-b2 * u ^ 2 + (a * z2) * u)) with hF
  have hdF : ∀ a : ℝ, HasDerivAt F (2 * a * X * F a) a := by
    intro a
    have e := ((dparam b1 z1 h1 a).const_mul l1).fun_add ((dparam b2 z2 h2 a).const_mul l2)
    refine HasDerivAt.congr_deriv e ?_
    rw [byparts b1 _ h1, byparts b2 _ h2]
    simp only [hF]
    set I1 := ∫ u in Ioi (0 : ℝ), cexp (-b1 * u ^ 2 + (a * z1) * u)
    set I2 := ∫ u in Ioi (0 : ℝ), cexp (-b2 * u ^ 2 + (a * z2) * u)
    have e1 : l1 * (z1 * ((1 + a * z1 * I1) / (2 * b1))) =
        (l1 * z1 / b1) / 2 + 2 * a * X * (l1 * I1) := by
      field_simp
      linear_combination a * I1 * l1 * hz1
    have e2 : l2 * (z2 * ((1 + a * z2 * I2) / (2 * b2))) =
        (l2 * z2 / b2) / 2 + 2 * a * X * (l2 * I2) := by
      field_simp
      linear_combination a * I2 * l2 * hz2
    rw [e1, e2]
    linear_combination hs / 2
  have hE : ∀ a : ℝ, HasDerivAt (fun a : ℝ => cexp (-(a ^ 2 * X)))
      (-(2 * a * X) * cexp (-(a ^ 2 * X))) a := by
    intro a
    have h : HasDerivAt (fun x : ℂ => cexp (-(x ^ 2 * X)))
        (cexp (-((a : ℂ) ^ 2 * X)) * (-(2 * a * X))) (a : ℂ) := by
      have e1 : HasDerivAt (fun x : ℂ => -(x ^ 2 * X)) (-(2 * a * X)) (a : ℂ) := by
        have a1 := ((hasDerivAt_pow 2 (a : ℂ)).mul_const X).fun_neg
        refine a1.congr_deriv ?_
        simp
      exact e1.cexp
    exact h.comp_ofReal.congr_deriv (by ring)
  have hc : ∀ a : ℝ, F a * cexp (-(a ^ 2 * X)) = F 0 * cexp (-(((0 : ℝ) : ℂ) ^ 2 * X)) := by
    intro a
    have hd : ∀ x : ℝ, HasDerivAt (fun a : ℝ => F a * cexp (-(a ^ 2 * X))) 0 x := by
      intro x
      exact ((hdF x).fun_mul (hE x)).congr_deriv (by ring)
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) a 0
  have h0 : F 0 = (l1 * ((Real.pi / b1) ^ (1 / 2 : ℂ) / 2) +
      l2 * ((Real.pi / b2) ^ (1 / 2 : ℂ) / 2)) := by
    simp only [hF, ofReal_zero, zero_mul, add_zero]
    rw [integral_gaussian_complex_Ioi h1, integral_gaussian_complex_Ioi h2]
  have := hc a
  rw [← h0]
  change F a = _
  rw [exp_neg] at this
  have hne := exp_ne_zero (a ^ 2 * X)
  field_simp at this
  rw [this]; simp [mul_comm]

lemma gaussM (l1 l2 z1 z2 b1 b2 m1 m2 Y : ℂ) (h1 : 0 < b1.re) (h2 : 0 < b2.re)
    (hm : m1 / b1 + m2 / b2 = 0) (hm1 : m1 * z1 = 2 * b1 * Y * l1)
    (hm2 : m2 * z2 = 2 * b2 * Y * l2) (a : ℝ) :
    m1 * (∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-b1 * u ^ 2 + (a * z1) * u)) +
      m2 * (∫ u in Ioi (0 : ℝ), (u : ℂ) * cexp (-b2 * u ^ 2 + (a * z2) * u)) =
    a * Y * (l1 * (∫ u in Ioi (0 : ℝ), cexp (-b1 * u ^ 2 + (a * z1) * u)) +
      l2 * (∫ u in Ioi (0 : ℝ), cexp (-b2 * u ^ 2 + (a * z2) * u))) := by
  have hb1 : b1 ≠ 0 := by rintro rfl; simp at h1
  have hb2 : b2 ≠ 0 := by rintro rfl; simp at h2
  rw [byparts b1 _ h1, byparts b2 _ h2]
  set I1 := ∫ u in Ioi (0 : ℝ), cexp (-b1 * u ^ 2 + (a * z1) * u)
  set I2 := ∫ u in Ioi (0 : ℝ), cexp (-b2 * u ^ 2 + (a * z2) * u)
  have e1 : m1 * ((1 + a * z1 * I1) / (2 * b1)) = (m1 / b1) / 2 + a * Y * (l1 * I1) := by
    field_simp
    linear_combination a * I1 * hm1
  have e2 : m2 * ((1 + a * z2 * I2) / (2 * b2)) = (m2 / b2) / 2 + a * Y * (l2 * I2) := by
    field_simp
    linear_combination a * I2 * hm2
  rw [e1, e2]
  linear_combination hm / 2

/-- branch bookkeeping -/
lemma branch (τ : ℂ) (hτ : 0 < τ.im) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) (s : ℂ) :
    cexp (θ * I * s) * (τ * cexp (-(θ * I))) ^ s = τ ^ s := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have ha : 0 < arg τ ∧ arg τ < Real.pi := by
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hτ.le) fun h => ?_, lt_of_le_of_ne (arg_le_pi τ) fun h => ?_⟩
    · have := (arg_eq_zero_iff.1 h.symm).2; linarith
    · have := (arg_eq_pi_iff.1 h).2; linarith
  have e : τ * cexp (-(θ * I)) = cexp (log τ - θ * I) := by
    rw [sub_eq_add_neg, exp_add, exp_log hτ0]
  rw [cpow_def_of_ne_zero (mul_ne_zero hτ0 (exp_ne_zero _)), cpow_def_of_ne_zero hτ0, e, log_exp,
    ← exp_add]
  · congr 1; ring
  · simp [log_im]; linarith [ha.1]
  · simp [log_im]; linarith [ha.2]

/-- generating function of the coefficients, `ζ = i y` -/
noncomputable def V (ν N k : ℕ) (ζ : ℂ) : ℂ :=
  (cexp (k * ζ) + (-1) ^ ν * cexp ((2 * N - k) * ζ)) / (1 - cexp (2 * N * ζ))

noncomputable def aa (N k j : ℕ) : ℝ := 2 * N * j + k
noncomputable def bb (N k j : ℕ) : ℝ := 2 * N * (j + 1) - k

lemma V_part (ν N k : ℕ) (ζ : ℂ) (h : cexp (2 * N * ζ) ≠ 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, (cexp (aa N k j * ζ) + (-1) ^ ν * cexp (bb N k j * ζ)) =
      V ν N k ζ * (1 - cexp (J * (2 * N * ζ))) := by
  have h' : 1 - cexp (2 * N * ζ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, V]
    have e1 : cexp (aa N k J * ζ) = cexp (J * (2 * N * ζ)) * cexp (k * ζ) := by
      rw [← exp_add]; congr 1; simp only [aa]; push_cast; ring
    have e2 : cexp (bb N k J * ζ) = cexp (J * (2 * N * ζ)) * cexp ((2 * N - k) * ζ) := by
      rw [← exp_add]; congr 1; simp only [bb]; push_cast; ring
    have e3 : cexp ((J + 1 : ℕ) * (2 * N * ζ)) = cexp (J * (2 * N * ζ)) * cexp (2 * N * ζ) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e1, e2, e3]
    generalize cexp (J * (2 * N * ζ)) = A
    generalize cexp (k * ζ) = A1
    generalize cexp ((2 * N - k) * ζ) = A2
    generalize cexp (2 * N * ζ) = A3 at h' ⊢
    field_simp
    ring

lemma nexp (N : ℕ) (hN : 1 ≤ N) (ζ : ℂ) (h : ζ.re < 0) : ‖cexp (2 * N * ζ)‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : (2 * N * ζ).re = 2 * N * ζ.re := by simp
  rw [this]; nlinarith

lemma ne1 (N : ℕ) (hN : 1 ≤ N) (ζ : ℂ) (h : ζ.re < 0) : cexp (2 * N * ζ) ≠ 1 := by
  intro h1; have := nexp N hN ζ h; rw [h1] at this; simp at this

lemma exp1 (x : ℂ) (hx : x.re ≤ 0) : ‖1 - cexp x‖ ≤ 2 * ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · rw [norm_sub_rev]; exact Complex.norm_exp_sub_one_le h
  · have : ‖cexp x‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.2 hx
    calc ‖1 - cexp x‖ ≤ ‖(1 : ℂ)‖ + ‖cexp x‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
      _ ≤ _ := by linarith

lemma V_bound (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hk : k + ν ≤ N) (z : ℂ) (hz : z.re < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → ‖(u : ℂ) ^ (1 - ν) * V ν N k (z * u)‖ ≤ C * Real.exp u := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
  set c : ℝ := 2 * N * (-z.re) with hc
  have hc0 : 0 < c := by have : 0 < -z.re := by linarith
                         positivity
  -- numerator bound
  have hnum : ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, 0 < u →
      ‖(u : ℂ) ^ (1 - ν) * (cexp (k * (z * u)) + (-1) ^ ν * cexp ((2 * N - k) * (z * u)))‖ ≤ D * u := by
    have hre : ∀ u : ℝ, (z * u).re = z.re * u := fun u => by simp
    have hr1 : ∀ (r u : ℝ), 0 ≤ r → 0 < u → ‖cexp ((r : ℂ) * (z * u))‖ ≤ 1 := by
      intro r u hr hu
      rw [norm_exp, re_ofReal_mul, hre]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hr
        (mul_nonpos_of_nonpos_of_nonneg hz.le hu.le))
    have hk2 : ((2 * N - k : ℝ) : ℂ) = 2 * N - k := by push_cast; ring
    interval_cases ν
    · refine ⟨2, by norm_num, fun u hu => ?_⟩
      have h1 := hr1 k u (Nat.cast_nonneg k) hu
      have h2 := hr1 (2 * N - k) u (by linarith) hu
      rw [hk2] at h2
      rw [ofReal_natCast] at h1
      rw [norm_mul, Nat.sub_zero, pow_one, norm_real, Real.norm_eq_abs, abs_of_pos hu, pow_zero, one_mul,
        mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) hu.le
      linarith
    · refine ⟨2 * (‖((2 * N - 2 * k : ℝ) : ℂ)‖ * ‖z‖), by positivity, fun u hu => ?_⟩
      have h1 := hr1 k u (Nat.cast_nonneg k) hu
      rw [ofReal_natCast] at h1
      have e : cexp (k * (z * u)) + (-1) ^ 1 * cexp ((2 * N - k) * (z * u)) =
          cexp (k * (z * u)) * (1 - cexp (((2 * N - 2 * k : ℝ) : ℂ) * (z * u))) := by
        rw [mul_sub, ← exp_add]
        have : (k : ℂ) * (z * u) + ((2 * N - 2 * k : ℝ) : ℂ) * (z * u) = (2 * N - k) * (z * u) := by
          push_cast; ring
        rw [this]; ring
      rw [Nat.sub_self, pow_zero, one_mul, e, norm_mul]
      have h3 := exp1 (((2 * N - 2 * k : ℝ) : ℂ) * (z * u)) (by
        rw [re_ofReal_mul, hre]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonpos_of_nonneg hz.le hu.le))
      have h4 : ‖((2 * N - 2 * k : ℝ) : ℂ) * (z * u)‖ = ‖((2 * N - 2 * k : ℝ) : ℂ)‖ * ‖z‖ * u := by
        rw [norm_mul, norm_mul, norm_real u, Real.norm_eq_abs u, abs_of_pos hu]; ring
      rw [h4] at h3
      calc _ ≤ 1 * (2 * (‖((2 * N - 2 * k : ℝ) : ℂ)‖ * ‖z‖ * u)) :=
            mul_le_mul h1 h3 (norm_nonneg _) zero_le_one
        _ = _ := by ring
  obtain ⟨D, hD0, hD⟩ := hnum
  refine ⟨D * ((1 + c) / c), by positivity, fun u hu => ?_⟩
  have hden : c * u / (1 + c * u) ≤ ‖1 - cexp (2 * N * (z * u))‖ := by
    have h1 : ‖cexp (2 * N * (z * u))‖ = Real.exp (-(c * u)) := by
      rw [norm_exp]; congr 1
      have : (2 * N * (z * u) : ℂ) = ((2 * N : ℝ) : ℂ) * (z * (u : ℂ)) := by push_cast; ring
      rw [this, re_ofReal_mul, re_mul_ofReal]; rw [hc]; ring
    have h2 : 1 - Real.exp (-(c * u)) ≤ ‖1 - cexp (2 * N * (z * u))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (cexp (2 * N * (z * u)))
      rwa [norm_one, h1] at this
    refine le_trans ?_ h2
    have h3 : Real.exp (-(c * u)) ≤ (1 + c * u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * u)])
    have h4 : c * u / (1 + c * u) = 1 - (1 + c * u)⁻¹ := by
      have : 1 + c * u ≠ 0 := by positivity
      field_simp; ring
    rw [h4]; linarith
  have hpos : 0 < c * u / (1 + c * u) := by positivity
  rw [V, ← mul_div_assoc, norm_div]
  calc _ ≤ D * u / (c * u / (1 + c * u)) := div_le_div₀ (by positivity) (hD u hu) hpos hden
    _ = D * ((1 + c * u) / c) := by field_simp
    _ ≤ D * ((1 + c) / c * Real.exp u) := by
        refine mul_le_mul_of_nonneg_left ?_ hD0
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hc0.le
        have h1 := Real.add_one_le_exp u
        have h2 := Real.one_le_exp hu.le
        nlinarith
    _ = _ := by ring

lemma V_cont (ν N k : ℕ) (hN : 1 ≤ N) (z : ℂ) (hz : z.re < 0) :
    ContinuousOn (fun u : ℝ => V ν N k (z * u)) (Ioi 0) := by
  unfold V
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
  refine sub_ne_zero.2 (Ne.symm (ne1 N hN _ ?_))
  have : (z * u).re = z.re * u := by simp
  rw [this]; exact mul_neg_of_neg_of_pos hz hu

lemma dct (Q : ℝ → ℂ) (hQ : IntegrableOn Q (Ioi 0)) (c : ℂ) (hc : c.re < 0) :
    Tendsto (fun J : ℕ => ∫ u in Ioi (0 : ℝ), Q u * (1 - cexp (J * (c * u)))) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Q u)) := by
  refine tendsto_integral_of_dominated_convergence (fun u => ‖Q u‖ * 2) ?_ (hQ.norm.mul_const 2) ?_ ?_
  · intro J
    exact hQ.aestronglyMeasurable.mul (by fun_prop : Continuous fun u : ℝ =>
      1 - cexp (J * (c * u))).aestronglyMeasurable
  · intro J
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    have : ‖cexp (J * (c * u))‖ ≤ 1 := by
      rw [norm_exp]
      have e : (J * (c * u)).re = J * (c.re * u) := by simp
      rw [e]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg J)
        (mul_nonpos_of_nonpos_of_nonneg hc.le (le_of_lt hu)))
    rw [norm_one]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : Tendsto (fun J : ℕ => cexp (J * (c * u))) atTop (𝓝 0) := by
      have e : (fun J : ℕ => cexp (J * (c * u))) = fun J : ℕ => cexp (c * u) ^ J := by
        ext J; rw [← exp_nat_mul]
      rw [e]
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      rw [norm_exp, Real.exp_lt_one_iff]
      have : (c * u).re = c.re * u := by simp
      rw [this]; exact mul_neg_of_neg_of_pos hc hu
    simpa using (h.const_sub 1).const_mul (Q u)

noncomputable def EI' (ν N k : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if n ≡ (k : ℤ) [ZMOD (2 * N : ℤ)] then
    (n.sign : ℂ) * (n : ℂ) ^ (1 - ν) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((n : ℂ) ^ 2 / (4 * N))) else 0

lemma EI_lim (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hνk : ν ≤ k) (hk : k + ν ≤ N) (τ : ℂ)
    (hτ : 0 < τ.im) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J,
      ((aa N k j : ℂ) ^ (1 - ν) * cexp ((aa N k j) ^ 2 * (Real.pi * I * τ / (2 * N))) +
        (-1) ^ ν * ((bb N k j : ℂ) ^ (1 - ν) * cexp ((bb N k j) ^ 2 * (Real.pi * I * τ / (2 * N))))))
      atTop (𝓝 (EI' ν N k τ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  set f : ℤ → ℂ := fun n => if n ≡ (k : ℤ) [ZMOD (2 * N : ℤ)] then
    (n.sign : ℂ) * (n : ℂ) ^ (1 - ν) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((n : ℂ) ^ 2 / (4 * N))) else 0 with hf
  set ρ : ℝ := Real.pi * τ.im / (2 * N) with hρ
  have hρ0 : 0 < ρ := by have := Real.pi_pos; positivity
  have hnorm : ∀ n : ℤ, ‖f n‖ ≤ |(n : ℝ)| ^ (1 - ν) * Real.exp (-ρ * |(n : ℝ)|) := by
    intro n
    simp only [hf]
    split_ifs with h
    · have e1 : ‖Complex.exp (2 * Real.pi * Complex.I * τ * ((n : ℂ) ^ 2 / (4 * N)))‖ ≤
          Real.exp (-ρ * |(n : ℝ)|) := by
        rw [norm_exp]
        have e2 : (2 * Real.pi * Complex.I * τ * ((n : ℂ) ^ 2 / (4 * N))) =
            ((2 * Real.pi * ((n : ℝ) ^ 2 / (4 * N)) : ℝ) : ℂ) * (I * τ) := by push_cast; ring
        rw [e2, re_ofReal_mul, I_mul_re]
        apply Real.exp_le_exp.2
        have h3 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
          rcases eq_or_ne n 0 with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
            rw [← sq_abs]; nlinarith
        have e3 : 2 * Real.pi * ((n : ℝ) ^ 2 / (4 * N)) * -τ.im = -ρ * (n : ℝ) ^ 2 := by
          rw [hρ]; field_simp; ring
        rw [e3]
        nlinarith
      have e4 : ‖(n.sign : ℂ)‖ ≤ 1 := by
        rcases lt_trichotomy n 0 with h | h | h
        · simp [Int.sign_eq_neg_one_of_neg h]
        · simp [h]
        · simp [Int.sign_eq_one_of_pos h]
      have e5 : ‖(n : ℂ)‖ = |(n : ℝ)| := by
        rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
      rw [norm_mul, norm_mul, norm_pow, e5]
      refine mul_le_mul ?_ e1 (norm_nonneg _) (by positivity)
      exact mul_le_of_le_one_left (by positivity) e4
    · rw [norm_zero]; positivity
  have hsf : Summable f := by
    have hs := Real.summable_pow_mul_exp_neg_nat_mul (1 - ν) hρ0
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_norm_bounded hs fun n => ?_
      simpa using hnorm n
    · refine Summable.of_norm_bounded hs fun n => ?_
      simpa using hnorm (-n)
  have hsum : HasSum f (EI' ν N k τ) := hsf.hasSum
  have hinj : Function.Injective (fun j : ℤ => 2 * (N : ℤ) * j + k) := by
    intro a b h
    have h' : 2 * (N : ℤ) * a = 2 * (N : ℤ) * b := by simpa using h
    exact mul_left_cancel₀ (by positivity) h'
  have h1 : HasSum (f ∘ fun j : ℤ => 2 * (N : ℤ) * j + k) (EI' ν N k τ) := by
    refine (hinj.hasSum_iff ?_).2 hsum
    intro n hn
    simp only [hf]
    rw [if_neg]
    intro h
    apply hn
    obtain ⟨c, hc⟩ := h.symm.dvd
    exact ⟨c, by simp only; linarith⟩
  have h2 := h1.nat_add_neg_add_one.tendsto_sum_nat
  refine h2.congr fun J => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, hf]
  have hm : ∀ j : ℤ, 2 * (N : ℤ) * j + k ≡ k [ZMOD (2 * N : ℤ)] := by
    intro j
    exact (Int.modEq_iff_dvd.2 ⟨-j, by ring⟩)
  rw [if_pos (hm _), if_pos (hm _)]
  have ea : ((2 * (N : ℤ) * j + k : ℤ) : ℂ) = (aa N k j : ℂ) := by simp only [aa]; push_cast; ring
  have eb : ((2 * (N : ℤ) * (-(j + 1)) + k : ℤ) : ℂ) = -(bb N k j : ℂ) := by
    simp only [bb]; push_cast; ring
  rw [ea, eb]
  have hx : ∀ x : ℂ, 2 * Real.pi * I * τ * (x ^ 2 / (4 * N)) = x ^ 2 * (Real.pi * I * τ / (2 * N)) := by
    intro x; field_simp; ring
  rw [hx, hx, neg_sq]
  have hsb : (2 * (N : ℤ) * (-(j + 1)) + k).sign = -1 := by
    apply Int.sign_eq_neg_one_of_neg
    have : (k : ℤ) ≤ N := by omega
    have h3 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have h4 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    nlinarith
  rw [hsb]
  have hsa : ((2 * (N : ℤ) * j + k).sign : ℂ) * (aa N k j : ℂ) ^ (1 - ν) = (aa N k j : ℂ) ^ (1 - ν) := by
    rcases Nat.eq_zero_or_pos (2 * N * j + k) with h0 | h0
    · have hk0 : k = 0 := by omega
      have hν0 : ν = 0 := by omega
      have : (aa N k j : ℂ) = 0 := by
        have : aa N k j = ((2 * N * j + k : ℕ) : ℝ) := by simp [aa]
        rw [this, h0]; simp
      rw [this, hν0]; simp
    · rw [Int.sign_eq_one_of_pos (by exact_mod_cast h0)]; simp
  rw [hsa]
  congr 1
  interval_cases ν <;> simp



/-- `sinh x / x` -/
noncomputable def Sh : ℂ → ℂ := dslope Complex.sinh 0

lemma Sh_ne {x : ℂ} (hx : x ≠ 0) : Sh x = Complex.sinh x / x := by
  rw [Sh, dslope_of_ne _ hx, slope_def_field]; simp

lemma Sh_zero : Sh 0 = 1 := by
  rw [Sh, dslope_same, (Complex.hasDerivAt_sinh 0).deriv]; simp

lemma dsl (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) := by
  have := (Complex.differentiableOn_dslope (f := f) (s := univ) (c := 0) univ_mem).2
    hf.differentiableOn
  exact differentiableOn_univ.1 this

lemma Sh_diff : Differentiable ℂ Sh := dsl _ Complex.differentiable_sinh

lemma Sh_even (x : ℂ) : Sh (-x) = Sh x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Sh_ne hx, Sh_ne (neg_ne_zero.2 hx), Complex.sinh_neg, neg_div_neg_eq]

noncomputable def P (N k : ℕ) (x : ℂ) : ℂ := Sh (N * x) - Complex.cosh ((N - k) * x)

lemma P_diff (N k : ℕ) : Differentiable ℂ (P N k) := by
  unfold P
  exact (Sh_diff.comp (by fun_prop)).sub (Complex.differentiable_cosh.comp (by fun_prop))

lemma P_even (N k : ℕ) (x : ℂ) : P N k (-x) = P N k x := by
  simp only [P, mul_neg, Sh_even, Complex.cosh_neg]

lemma P_zero (N k : ℕ) : P N k 0 = 0 := by simp [P, Sh_zero]

lemma P_deriv (N k : ℕ) : deriv (P N k) 0 = 0 := by
  have h := ((P_diff N k) 0).hasDerivAt
  have h2 : HasDerivAt (fun x => P N k (-x)) (-deriv (P N k) 0) 0 := by
    have h' : HasDerivAt (P N k) (deriv (P N k) 0) (-0) := by simpa using h
    exact (HasDerivAt.comp (0 : ℂ) h' (hasDerivAt_neg (0 : ℂ))).congr_deriv (by simp)
  simp only [P_even] at h2
  have := h.unique h2
  linear_combination this / 2

noncomputable def P2 (N k : ℕ) : ℂ → ℂ := dslope (dslope (P N k) 0) 0

lemma P2_diff (N k : ℕ) : Differentiable ℂ (P2 N k) := dsl _ (dsl _ (P_diff N k))

lemma P2_ne (N k : ℕ) {x : ℂ} (hx : x ≠ 0) : P2 N k x = P N k x / x ^ 2 := by
  rw [P2, dslope_of_ne _ hx, slope_def_field, dslope_same, P_deriv, dslope_of_ne _ hx,
    slope_def_field, P_zero]
  field_simp
  ring

lemma P2_even (N k : ℕ) (x : ℂ) : P2 N k (-x) = P2 N k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [P2_ne N k hx, P2_ne N k (neg_ne_zero.2 hx), P_even]; ring

/-- numerator -/
noncomputable def Nu (ν N k : ℕ) (x : ℂ) : ℂ :=
  if ν = 0 then 2 / (Real.sqrt Real.pi : ℂ) * P2 N k x
  else 1 / (Real.sqrt Real.pi : ℂ) * ((N - k) * Sh ((N - k) * x))

noncomputable def G (ν N k : ℕ) (x : ℂ) : ℂ := Nu ν N k x / (N * Sh (N * x))

lemma Nu_diff (ν N k : ℕ) : Differentiable ℂ (Nu ν N k) := by
  unfold Nu
  split_ifs
  · exact (P2_diff N k).const_mul _
  · exact ((Sh_diff.comp (by fun_prop)).const_mul _).const_mul _

lemma Nu_even (ν N k : ℕ) (x : ℂ) : Nu ν N k (-x) = Nu ν N k x := by
  simp only [Nu, mul_neg, Sh_even, P2_even]

lemma G_even (ν N k : ℕ) (x : ℂ) : G ν N k (-x) = G ν N k x := by
  simp only [G, Nu_even, mul_neg, Sh_even]

lemma G_diff (ν N k : ℕ) (hN : 1 ≤ N) (x : ℂ) (hx : Sh (N * x) ≠ 0) :
    DifferentiableAt ℂ (G ν N k) x := by
  unfold G
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : Differentiable ℂ fun x : ℂ => (N : ℂ) * Sh (N * x) :=
    (Sh_diff.comp (by fun_prop)).const_mul _
  exact (Nu_diff ν N k x).div (h x) (mul_ne_zero hN' hx)

lemma sq_even {g : ℂ → ℂ} (hev : ∀ x, g (-x) = g x) {x y : ℂ} (h : x ^ 2 = y ^ 2) : g x = g y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · rw [h]
  · rw [h, hev]

lemma evenSqrt (g : ℂ → ℂ) (hev : ∀ x, g (-x) = g x) (w : ℂ) (hw : w ≠ 0)
    (hg : DifferentiableAt ℂ g (w ^ (2 : ℂ)⁻¹)) :
    DifferentiableAt ℂ (fun w => g (w ^ (2 : ℂ)⁻¹)) w := by
  by_cases h : w ∈ slitPlane
  · exact hg.comp w (differentiableAt_id.cpow_const h)
  · have h' : -w ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h ⊢
      push Not at h
      left
      have : w.re ≠ 0 := fun h0 => hw (Complex.ext h0 h.2)
      have := lt_of_le_of_ne h.1 this
      simpa using this
    have key : ∀ w : ℂ, (I * (-w) ^ (2 : ℂ)⁻¹) ^ 2 = (w ^ (2 : ℂ)⁻¹) ^ 2 := by
      intro w
      rw [mul_pow, cpow_ofNat_inv_pow, cpow_ofNat_inv_pow, I_sq]; ring
    have e : (fun w => g (w ^ (2 : ℂ)⁻¹)) = fun w => g (I * (-w) ^ (2 : ℂ)⁻¹) :=
      funext fun w => (sq_even hev (key w)).symm
    rw [e]
    have hg' : DifferentiableAt ℂ g (I * (-w) ^ (2 : ℂ)⁻¹) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (key w) with h2 | h2
      · rw [h2]; exact hg
      · rw [h2]
        have e2 : g = fun x => g (-x) := funext fun x => (hev x).symm
        rw [e2]
        have : DifferentiableAt ℂ g (- -(w ^ (2 : ℂ)⁻¹)) := by simpa using hg
        exact this.comp _ differentiableAt_id.neg
    exact hg'.comp w ((differentiableAt_id.neg.cpow_const h').const_mul I)

/-- the Borel transform -/
noncomputable def Bf (ν N k : ℕ) (ξ : ℂ) : ℂ := G ν N k ((2 * Real.pi * I / N * ξ) ^ (2 : ℂ)⁻¹)

lemma Bf_eq (ν N k : ℕ) (ξ ζ : ℂ) (h : ζ ^ 2 = 2 * Real.pi * I / N * ξ) :
    Bf ν N k ξ = G ν N k ζ := by
  refine sq_even (G_even ν N k) ?_
  rw [cpow_ofNat_inv_pow, h]

lemma Sh_zero_iff (N : ℕ) (hN : 1 ≤ N) (ξ ζ : ℂ) (h : ζ ^ 2 = 2 * Real.pi * I / N * ξ)
    (h0 : Sh (N * ζ) = 0) : ∃ m : ℕ, 1 ≤ m ∧ ξ = Real.pi * I * (m : ℂ) ^ 2 / (2 * N) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx : (N : ℂ) * ζ ≠ 0 := by
    intro h1; rw [h1, Sh_zero] at h0; exact one_ne_zero h0
  rw [Sh_ne hx, div_eq_zero_iff, or_iff_left hx] at h0
  have h1 : Complex.sin (N * ζ * I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 h1
  refine ⟨m.natAbs, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m.natAbs with h2 | h2
    · rw [Int.natAbs_eq_zero.1 h2] at hm
      simp at hm
      rcases hm with h3 | h3
      · exact absurd h3 (by omega)
      · exact absurd (by rw [h3, mul_zero]) hx
    · exact h2
  · have h3 : ((m.natAbs : ℕ) : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
      rw [← Int.cast_natCast (R := ℂ) m.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [h3]
    have h4 : -((N : ℂ) ^ 2 * ζ ^ 2) = (m : ℂ) ^ 2 * Real.pi ^ 2 := by
      have := congrArg (fun x => x ^ 2) hm
      simp only [mul_pow, I_sq] at this
      linear_combination this
    rw [h] at h4
    field_simp at h4 ⊢
    linear_combination I * h4 + 2 * N * ξ * I_sq

def pol (N : ℕ) : Set ℂ :=
  {ρ | ∃ m : ℕ, 1 ≤ m ∧ ρ = Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)}

lemma Bf_diff_ne (ν N k : ℕ) (hN : 1 ≤ N) (ξ : ℂ) (h0 : ξ ≠ 0) (h : ξ ∉ pol N) :
    DifferentiableAt ℂ (Bf ν N k) ξ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : 2 * Real.pi * I / N * ξ ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ hN') h0
    simp [hπ]
  have := evenSqrt (G ν N k) (G_even ν N k) _ hc (G_diff ν N k hN _ fun h1 =>
    h (Sh_zero_iff N hN ξ _ (by rw [cpow_ofNat_inv_pow]) h1))
  exact this.comp ξ (differentiableAt_id.const_mul _)

lemma pol_far (N : ℕ) (hN : 1 ≤ N) (ξ : ℂ) (h : ‖ξ‖ < 1 / N) : ξ ∉ pol N := by
  rintro ⟨m, hm, rfl⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [norm_div, norm_mul, norm_real, norm_I, mul_one, norm_pow, norm_natCast, norm_ofNat,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  rw [div_lt_div_iff₀ (by positivity) hN'] at h
  have h3 := Real.pi_gt_three
  have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have h5 : 3 ≤ Real.pi * (m : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma Bf_an (ν N k : ℕ) (hN : 1 ≤ N) : AnalyticAt ℂ (Bf ν N k) 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hb : Metric.ball (0 : ℂ) (1 / N) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with x hx hx2
    exact Bf_diff_ne ν N k hN x hx (pol_far N hN x (by simpa using hx2))
  · have h1 : ContinuousAt (fun ξ : ℂ => (2 * Real.pi * I / N * ξ) ^ (2 : ℂ)⁻¹) 0 := by
      have : ContinuousAt (fun w : ℂ => w ^ (2 : ℂ)⁻¹) 0 :=
        continuousAt_cpow_zero_of_re_pos (z := (2 : ℂ)⁻¹) (by norm_num) |>.comp
          (f := fun w : ℂ => (w, (2 : ℂ)⁻¹)) (by fun_prop)
      have h2 : ContinuousAt (fun ξ : ℂ => 2 * Real.pi * I / N * ξ) 0 := by fun_prop
      exact ContinuousAt.comp (g := fun w : ℂ => w ^ (2 : ℂ)⁻¹) (by simpa using this) h2
    have h3 : ContinuousAt (G ν N k) ((2 * Real.pi * I / N * 0) ^ (2 : ℂ)⁻¹) := by
      apply (G_diff ν N k hN _ _).continuousAt
      simp [Sh_zero]
    exact ContinuousAt.comp (g := G ν N k) h3 h1

lemma cp (u θ : ℝ) (hu : 0 < u) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) (q : ℕ) :
    (u : ℂ) * cexp (θ * I) * (((u ^ 2 : ℝ) : ℂ) * cexp (θ * I)) ^ ((q : ℂ) - 1 / 2) =
      (u : ℂ) ^ (2 * q) * cexp (θ / 2 * I) ^ (2 * q + 1) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have e1 : (u : ℂ) = cexp (Real.log u) := by rw [← ofReal_exp, Real.exp_log hu]
  have e2 : Complex.log (((u ^ 2 : ℝ) : ℂ) * cexp (θ * I)) = 2 * Real.log u + θ * I := by
    rw [Complex.log_ofReal_mul (by positivity) (exp_ne_zero _), Complex.log_exp (by simpa using h1)
      (by simpa using h2), Real.log_pow]
    push_cast; ring
  have hne : ((u ^ 2 : ℝ) : ℂ) * cexp (θ * I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (pow_pos hu 2).ne') (exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, e2, ← exp_nat_mul]
  have e3 : (u : ℂ) ^ (2 * q) = cexp ((2 * q : ℕ) * Real.log u) := by
    rw [exp_nat_mul, ← e1]
  rw [e3]
  nth_rewrite 1 [e1]
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1; push_cast; ring

lemma lap_pt (ν : ℕ) (hν : ν ≤ 1) (B : ℂ → ℂ) (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi)
    (τ : ℂ) (u : ℝ) (hu : 0 < u) :
    (|(2 : ℝ)| * u ^ ((2 : ℝ) - 1)) • laplaceIntegrand (3 / 2 - ν) B θ τ (u ^ (2 : ℝ)) =
      2 * cexp (θ / 2 * I) ^ (2 * (1 - ν) + 1) * ((u : ℂ) ^ (2 * (1 - ν)) *
        (cexp (-(cexp (θ / 2 * I) ^ 2 / τ) * u ^ 2) * B (u ^ 2 * cexp (θ / 2 * I) ^ 2))) := by
  have hl : cexp (θ / 2 * I) ^ 2 = cexp (θ * I) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h := cp u θ hu h1 h2 (1 - ν)
  have hη : (((3 / 2 - ν : ℝ) : ℂ) - 1) = (((1 - ν : ℕ) : ℂ) - 1 / 2) := by
    interval_cases ν <;> norm_num
  have e0 : u ^ ((2 : ℝ) - 1) = u := by norm_num
  have e1 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
  rw [laplaceIntegrand, hη, e0, e1, real_smul, hl]
  have e2 : -(((u ^ 2 : ℝ) : ℂ) * cexp (θ * I)) / τ = -(cexp (θ * I) / τ) * u ^ 2 := by
    push_cast; ring
  rw [e2]
  have e3 : ((|(2 : ℝ)| * u : ℝ) : ℂ) = 2 * u := by simp
  rw [e3]
  have e4 : (((u ^ 2 : ℝ) : ℂ) * cexp (θ * I)) = u ^ 2 * cexp (θ * I) := by push_cast; ring
  calc _ = 2 * ((u : ℂ) * cexp (θ * I) * (((u ^ 2 : ℝ) : ℂ) * cexp (θ * I)) ^ (((1 - ν : ℕ) : ℂ) - 1 / 2)) *
        (cexp (-(cexp (θ * I) / τ) * u ^ 2) * B (((u ^ 2 : ℝ) : ℂ) * cexp (θ * I))) := by ring
    _ = _ := by rw [h, e4]; ring

lemma lap_int (ν : ℕ) (hν : ν ≤ 1) (B : ℂ → ℂ) (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi)
    (τ : ℂ) :
    (∫ r in Ioi (0 : ℝ), laplaceIntegrand (3 / 2 - ν) B θ τ r) =
      2 * cexp (θ / 2 * I) ^ (2 * (1 - ν) + 1) * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (1 - ν)) *
        (cexp (-(cexp (θ / 2 * I) ^ 2 / τ) * u ^ 2) * B (u ^ 2 * cexp (θ / 2 * I) ^ 2)) := by
  rw [← integral_comp_rpow_Ioi _ (two_ne_zero (α := ℝ)), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => lap_pt ν hν B θ h1 h2 τ u hu

lemma lap_intble (ν : ℕ) (hν : ν ≤ 1) (B : ℂ → ℂ) (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi)
    (τ : ℂ) (h : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * (1 - ν)) *
        (cexp (-(cexp (θ / 2 * I) ^ 2 / τ) * u ^ 2) * B (u ^ 2 * cexp (θ / 2 * I) ^ 2))) (Ioi 0)) :
    IntegrableOn (laplaceIntegrand (3 / 2 - ν) B θ τ) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (two_ne_zero (α := ℝ))]
  have h' : IntegrableOn _ (Ioi (0 : ℝ)) := h.const_mul (2 * cexp (θ / 2 * I) ^ (2 * (1 - ν) + 1))
  exact h'.congr_fun (fun u hu => (lap_pt ν hν B θ h1 h2 τ u hu).symm) measurableSet_Ioi

lemma sinhne (N : ℕ) (hN : 1 ≤ N) (ζ : ℂ) (h : ζ.re < 0) :
    ζ ≠ 0 ∧ cexp (N * ζ) ^ 2 ≠ 1 := by
  refine ⟨by rintro rfl; simp at h, ?_⟩
  rw [← exp_nat_mul]
  have := ne1 N hN ζ h
  rwa [show ((2 : ℕ) : ℂ) * (N * ζ) = 2 * N * ζ by push_cast; ring]

lemma V_form (ν N k : ℕ) (ζ : ℂ) : V ν N k ζ = (cexp (k * ζ) + (-1) ^ ν *
    (cexp (N * ζ) ^ 2 / cexp (k * ζ))) / (1 - cexp (N * ζ) ^ 2) := by
  have e1 : cexp (2 * N * ζ) = cexp (N * ζ) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp ((2 * N - k) * ζ) = cexp (N * ζ) ^ 2 / cexp (k * ζ) := by
    rw [← e1, ← exp_sub]; congr 1; ring
  rw [V, e1, e2]

lemma G_V1 (N k : ℕ) (hN : 1 ≤ N) (hk : k + 1 ≤ N) (ζ : ℂ) (h : ζ.re < 0) :
    G 1 N k ζ = 1 / (Real.sqrt Real.pi : ℂ) * V 1 N k ζ := by
  obtain ⟨h0, h1⟩ := sinhne N hN ζ h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNk : (N : ℂ) - k ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : N ≠ k)
  rw [G, Nu, if_neg one_ne_zero, Sh_ne (mul_ne_zero hNk h0), Sh_ne (mul_ne_zero hN' h0), V_form,
    Complex.sinh, Complex.sinh]
  have e1 : cexp ((N - k) * ζ) = cexp (N * ζ) / cexp (k * ζ) := by rw [← exp_sub]; congr 1; ring
  rw [exp_neg, exp_neg, e1]
  have hA := exp_ne_zero (N * ζ)
  have hB := exp_ne_zero (k * ζ)
  generalize cexp (N * ζ) = A at *
  generalize cexp (k * ζ) = A' at *
  have h2 : A ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : 1 - A ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h4 : A - A⁻¹ ≠ 0 := by
    have : A - A⁻¹ = (A ^ 2 - 1) / A := by field_simp
    rw [this]; exact div_ne_zero h2 hA
  have e5 : A - A⁻¹ = (A ^ 2 - 1) / A := by field_simp
  rw [e5]
  generalize ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = s at *
  rw [one_div]
  generalize ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = s at *
  field_simp
  ring

lemma G_V0 (N k : ℕ) (hN : 1 ≤ N) (ζ : ℂ) (h : ζ.re < 0) :
    G 0 N k ζ = 2 / (Real.sqrt Real.pi : ℂ) * ((V 0 N k ζ + 1 / (N * ζ)) / ζ) := by
  obtain ⟨h0, h1⟩ := sinhne N hN ζ h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [G, Nu, if_pos rfl, P2_ne _ _ h0, P, Sh_ne (mul_ne_zero hN' h0), V_form,
    Complex.sinh, Complex.cosh]
  have e1 : cexp ((N - k) * ζ) = cexp (N * ζ) / cexp (k * ζ) := by rw [← exp_sub]; congr 1; ring
  rw [exp_neg, exp_neg, e1]
  have hA := exp_ne_zero (N * ζ)
  have hB := exp_ne_zero (k * ζ)
  generalize cexp (N * ζ) = A at *
  generalize cexp (k * ζ) = A' at *
  have h2 : A ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : 1 - A ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e5 : A - A⁻¹ = (A ^ 2 - 1) / A := by field_simp
  rw [e5, div_eq_mul_inv 2 ((Real.sqrt Real.pi : ℝ) : ℂ)]
  generalize ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = s at *
  field_simp
  ring

/-- the key passage to the limit -/
lemma core (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hνk : ν ≤ k) (hk : k + ν ≤ N) (τ : ℂ)
    (hτ : 0 < τ.im) (z1 z2 b1 b2 W1 W2 K : ℂ) (h1 : 0 < b1.re) (h2 : 0 < b2.re)
    (hz1 : z1.re < 0) (hz2 : z2.re < 0)
    (key : ∀ a : ℝ,
      W1 * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b1 * u ^ 2 + (a * z1) * u)) +
      W2 * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b2 * u ^ 2 + (a * z2) * u)) =
      K * ((a : ℂ) ^ (1 - ν) * cexp (a ^ 2 * (Real.pi * I * τ / (2 * N))))) :
    W1 * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * (cexp (-b1 * u ^ 2) * V ν N k (z1 * u))) +
      W2 * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * (cexp (-b2 * u ^ 2) * V ν N k (z2 * u))) =
      K * EI' ν N k τ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 1 - ν = 0 ∨ 1 - ν = 1 := by omega
  have hint : ∀ b z : ℂ, 0 < b.re → IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + z * u)) (Ioi 0) := by
    intro b z hb
    rcases hq with h | h
    · simpa [h] using gi b z hb
    · simpa [h] using giu b z hb
  have hQ : ∀ b z : ℂ, 0 < b.re → z.re < 0 → IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ (1 - ν) * (cexp (-b * u ^ 2) * V ν N k (z * u))) (Ioi 0) := by
    intro b z hb hz
    obtain ⟨C, _, hC⟩ := V_bound ν N k hN hν hk z hz
    have := gdom b hb 1 C (fun u : ℝ => (u : ℂ) ^ (1 - ν) * V ν N k (z * u))
      ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) ^ (1 - ν)).continuousOn.mul
        (V_cont ν N k hN z hz)) (by intro u hu; rw [one_mul]; exact hC u hu)
    exact this.congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hpart : ∀ b z : ℂ, 0 < b.re → z.re < 0 → ∀ J : ℕ,
      ∑ j ∈ Finset.range J,
        ((∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (aa N k j * z) * u)) +
          (-1) ^ ν * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (bb N k j * z) * u)) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * (cexp (-b * u ^ 2) * V ν N k (z * u)) *
        (1 - cexp (J * ((2 * N * z) * u))) := by
    intro b z hb hz J
    have e : ∀ j : ℕ,
        ((∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (aa N k j * z) * u)) +
          (-1) ^ ν * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (bb N k j * z) * u)) =
        ∫ u in Ioi (0 : ℝ), ((u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (aa N k j * z) * u) +
          (-1) ^ ν * ((u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (bb N k j * z) * u))) := by
      intro j
      rw [integral_add (hint b _ hb) ((hint b _ hb).const_mul _), integral_const_mul]
    have hi2 : ∀ j ∈ Finset.range J, IntegrableOn (fun u : ℝ =>
        (u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (aa N k j * z) * u) +
          (-1) ^ ν * ((u : ℂ) ^ (1 - ν) * cexp (-b * u ^ 2 + (bb N k j * z) * u))) (Ioi 0) :=
      fun j _ => (hint b _ hb).add ((hint b _ hb).const_mul _)
    rw [Finset.sum_congr rfl fun j _ => e j, ← integral_finsetSum _ hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have hzu : (z * u).re < 0 := by
      have : (z * u).re = z.re * u := by simp
      rw [this]; exact mul_neg_of_neg_of_pos hz hu'
    have hp := V_part ν N k (z * u) (ne1 N hN _ hzu) J
    have e2 : (2 * N * z) * (u : ℂ) = 2 * N * (z * u) := by ring
    rw [e2, mul_assoc, mul_assoc, ← hp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_add, exp_add, mul_assoc (aa N k j : ℂ), mul_assoc (bb N k j : ℂ)]
    ring
  have hlim1 := (dct _ (hQ b1 z1 h1 hz1) (2 * N * z1) (by
    have : (2 * N * z1).re = 2 * N * z1.re := by simp
    rw [this]; nlinarith)).const_mul W1
  have hlim2 := (dct _ (hQ b2 z2 h2 hz2) (2 * N * z2) (by
    have : (2 * N * z2).re = 2 * N * z2.re := by simp
    rw [this]; nlinarith)).const_mul W2
  have hlim := (EI_lim ν N k hN hν hνk hk τ hτ).const_mul K
  refine tendsto_nhds_unique (hlim1.add hlim2) (hlim.congr fun J => ?_)
  rw [← hpart b1 z1 h1 hz1 J, ← hpart b2 z2 h2 hz2 J, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination -(key (aa N k j)) - (-1) ^ ν * key (bb N k j)

/-- data of one lateral ray -/
lemma ray (τ : ℂ) (hτ : 0 < τ.im) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi)
    (hre : 0 < (cexp (-(θ * I)) * τ).re) :
    0 < (cexp (θ / 2 * I) ^ 2 / τ).re ∧
    (cexp (θ / 2 * I)) ^ 2 = (cexp (θ / 2 * I) ^ 2 / τ) * τ ∧
    cexp (θ / 2 * I) * (Real.pi / (cexp (θ / 2 * I) ^ 2 / τ)) ^ (1 / 2 : ℂ) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * τ ^ (1 / 2 : ℂ) := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hl : cexp (θ / 2 * I) ^ 2 = cexp (θ * I) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hl]
  refine ⟨?_, by field_simp, ?_⟩
  · have : cexp (θ * I) / τ = (cexp (-(θ * I)) * τ)⁻¹ := by
      rw [mul_inv, exp_neg, inv_inv, div_eq_mul_inv]
    rw [this, inv_re]
    refine div_pos hre (normSq_pos.2 (mul_ne_zero (exp_ne_zero _) hτ0))
  · have hb := branch (Real.pi * τ) (by rw [im_ofReal_mul]; exact mul_pos Real.pi_pos hτ) θ h0 h1
      (1 / 2)
    have e1 : (Real.pi : ℂ) / (cexp (θ * I) / τ) = Real.pi * τ * cexp (-(θ * I)) := by
      rw [exp_neg]; field_simp
    have e2 : cexp (θ / 2 * I) = cexp (θ * I * (1 / 2)) := by congr 1; ring
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [e1, e2, hb, cpow_def_of_ne_zero (mul_ne_zero hπ hτ0), cpow_def_of_ne_zero hπ,
      cpow_def_of_ne_zero hτ0, Complex.log_ofReal_mul Real.pi_pos hτ0, ← exp_add, ofReal_log
      Real.pi_pos.le]
    congr 1; ring

lemma sqrtpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num

lemma w0sq : cexp (Real.pi / 4 * I) ^ 2 = I := by
  rw [← exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I by push_cast; ring,
    exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

/-- the two directions in the `i y` plane -/
lemma zdat (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < Real.pi / 2) :
    ∃ r z1 z2 : ℂ, r ≠ 0 ∧ z1 = r * cexp (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I) ∧
      z2 = -(r * cexp (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I)) ∧
      r ^ 2 = 2 * Real.pi * I / N ∧ z1.re < 0 ∧ z2.re < 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  set κ := Real.sqrt (2 * Real.pi / N) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : (κ : ℂ) ^ 2 = 2 * Real.pi / N := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨κ * cexp (Real.pi / 4 * I), _, _, mul_ne_zero (by exact_mod_cast hκ0.ne') (exp_ne_zero _),
    rfl, rfl, ?_, ?_, ?_⟩
  · rw [mul_pow, hκ2, w0sq]; ring
  · have e : (κ : ℂ) * cexp (Real.pi / 4 * I) * cexp (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I) =
        κ * cexp (((ε / 2 + Real.pi / 2 : ℝ) : ℂ) * I) := by
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    rw [e, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
    nlinarith
  · have e : (κ : ℂ) * cexp (Real.pi / 4 * I) * cexp (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I) =
        κ * cexp (((Real.pi / 2 - ε / 2 : ℝ) : ℂ) * I) := by
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    rw [e, neg_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
    nlinarith

lemma Bray (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hk : k + ν ≤ N) (l z : ℂ)
    (hz2 : z ^ 2 = 2 * Real.pi * I / N * l ^ 2) (hz : z.re < 0) :
    (∀ u : ℝ, Bf ν N k (u ^ 2 * l ^ 2) = G ν N k (z * u)) ∧
    ContinuousOn (fun u : ℝ => Bf ν N k (u ^ 2 * l ^ 2)) (Ioi 0) ∧
    ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      ‖(u : ℂ) ^ (2 * (1 - ν)) * Bf ν N k (u ^ 2 * l ^ 2)‖ ≤ C * Real.exp u := by
  have hB : ∀ u : ℝ, Bf ν N k (u ^ 2 * l ^ 2) = G ν N k (z * u) := fun u =>
    Bf_eq ν N k _ _ (by rw [mul_pow, hz2]; ring)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hre : ∀ u : ℝ, 0 < u → (z * u).re < 0 := by
    intro u hu
    have : (z * u).re = z.re * u := by simp
    rw [this]; exact mul_neg_of_neg_of_pos hz hu
  refine ⟨hB, ?_⟩
  simp_rw [hB]
  have hVc := V_cont ν N k hN z hz
  obtain ⟨C, hC0, hC⟩ := V_bound ν N k hN hν hk z hz
  interval_cases ν
  · constructor
    · refine ContinuousOn.congr (f := fun u : ℝ => 2 / (Real.sqrt Real.pi : ℂ) *
        ((V 0 N k (z * u) + 1 / (N * (z * u))) / (z * u))) ?_ fun u hu => G_V0 N k hN _ (hre u hu)
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (hVc.add
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)) (by fun_prop) ?_)
      · intro u hu
        exact mul_ne_zero hN' (mul_ne_zero hz0 (by exact_mod_cast (ne_of_gt hu)))
      · intro u hu
        exact mul_ne_zero hz0 (by exact_mod_cast (ne_of_gt hu))
    · refine ⟨‖2 / (Real.sqrt Real.pi : ℂ)‖ * (C / ‖z‖ + ‖1 / (N * z ^ 2)‖), fun u hu => ?_⟩
      have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      have e : (u : ℂ) ^ (2 * (1 - 0)) * G 0 N k (z * u) = 2 / (Real.sqrt Real.pi : ℂ) *
          ((u : ℂ) ^ (1 - 0) * V 0 N k (z * u) / z + 1 / (N * z ^ 2)) := by
        rw [G_V0 N k hN _ (hre u hu), div_eq_mul_inv 2 ((Real.sqrt Real.pi : ℝ) : ℂ)]
        generalize ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = s
        simp only [Nat.sub_zero, mul_one, pow_one]
        field_simp
      rw [e, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [add_mul, norm_div]
      refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hu.le))
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hC u hu) (norm_nonneg _)
  · constructor
    · refine ContinuousOn.congr (f := fun u : ℝ => 1 / (Real.sqrt Real.pi : ℂ) *
        V 1 N k (z * u)) ?_ fun u hu => G_V1 N k hN hk _ (hre u hu)
      exact continuousOn_const.mul hVc
    · refine ⟨‖1 / (Real.sqrt Real.pi : ℂ)‖ * C, fun u hu => ?_⟩
      have := hC u hu
      simp only [Nat.sub_self, mul_zero, pow_zero, one_mul] at this ⊢
      rw [G_V1 N k hN hk _ (hre u hu), norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

lemma Bint (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hk : k + ν ≤ N) (l z β : ℂ)
    (hz2 : z ^ 2 = 2 * Real.pi * I / N * l ^ 2) (hz : z.re < 0) (hβ : 0 < β.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * (1 - ν)) *
      (cexp (-β * u ^ 2) * Bf ν N k (u ^ 2 * l ^ 2))) (Ioi 0) := by
  obtain ⟨_, hc, C, hC⟩ := Bray ν N k hN hν hk l z hz2 hz
  have := gdom β hβ 1 C (fun u : ℝ => (u : ℂ) ^ (2 * (1 - ν)) * Bf ν N k (u ^ 2 * l ^ 2))
    ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) ^ (2 * (1 - ν))).continuousOn.mul hc)
    (by intro u hu; rw [one_mul]; exact hC u hu)
  exact this.congr_fun (fun u _ => by ring) measurableSet_Ioi

/-- one ray in terms of `V`, `ν = 1` -/
lemma side1 (N k : ℕ) (hN : 1 ≤ N) (hk : k + 1 ≤ N) (l z β : ℂ)
    (hz2 : z ^ 2 = 2 * Real.pi * I / N * l ^ 2) (hz : z.re < 0) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (1 - 1)) *
      (cexp (-β * u ^ 2) * Bf 1 N k (u ^ 2 * l ^ 2))) =
    1 / (Real.sqrt Real.pi : ℂ) *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 1) * (cexp (-β * u ^ 2) * V 1 N k (z * u)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hre : (z * u).re < 0 := by
    have : (z * u).re = z.re * u := by simp
    rw [this]; exact mul_neg_of_neg_of_pos hz hu
  simp only [(Bray 1 N k hN le_rfl hk l z hz2 hz).1, G_V1 N k hN hk _ hre, Nat.sub_self, mul_zero,
    pow_zero]
  ring

/-- one ray in terms of `V`, `ν = 0` -/
lemma side0 (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) (l z β : ℂ)
    (hz2 : z ^ 2 = 2 * Real.pi * I / N * l ^ 2) (hz : z.re < 0) (hβ : 0 < β.re) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (1 - 0)) *
      (cexp (-β * u ^ 2) * Bf 0 N k (u ^ 2 * l ^ 2))) =
    2 / (Real.sqrt Real.pi : ℂ) / z *
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 0) * (cexp (-β * u ^ 2) * V 0 N k (z * u))) +
    2 / (Real.sqrt Real.pi : ℂ) / (N * z ^ 2) * ((Real.pi / β) ^ (1 / 2 : ℂ) / 2) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hre : ∀ u : ℝ, 0 < u → (z * u).re < 0 := by
    intro u hu
    have : (z * u).re = z.re * u := by simp
    rw [this]; exact mul_neg_of_neg_of_pos hz hu
  have hpt : ∀ u : ℝ, 0 < u → (u : ℂ) ^ (2 * (1 - 0)) *
      (cexp (-β * u ^ 2) * Bf 0 N k (u ^ 2 * l ^ 2)) =
      2 / (Real.sqrt Real.pi : ℂ) / z * ((u : ℂ) ^ (1 - 0) * (cexp (-β * u ^ 2) * V 0 N k (z * u))) +
      2 / (Real.sqrt Real.pi : ℂ) / (N * z ^ 2) * cexp (-β * u ^ 2) := by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    rw [(Bray 0 N k hN (by omega) (by omega) l z hz2 hz).1, G_V0 N k hN _ (hre u hu),
      div_eq_mul_inv 2 ((Real.sqrt Real.pi : ℝ) : ℂ)]
    generalize ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = s
    generalize cexp (-β * u ^ 2) = g
    simp only [Nat.sub_zero, mul_one, pow_one]
    field_simp
  obtain ⟨C, _, hC⟩ := V_bound 0 N k hN (by omega) (by omega) z hz
  have hi1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (1 - 0) * (cexp (-β * u ^ 2) * V 0 N k (z * u)))
      (Ioi 0) := by
    have := gdom β hβ 1 C (fun u : ℝ => (u : ℂ) ^ (1 - 0) * V 0 N k (z * u))
      ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) ^ (1 - 0)).continuousOn.mul
        (V_cont 0 N k hN z hz)) (by intro u hu; rw [one_mul]; exact hC u hu)
    exact this.congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hi2 : IntegrableOn (fun u : ℝ => cexp (-β * u ^ 2)) (Ioi 0) := by
    simpa using gi β 0 hβ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => hpt u hu,
    integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_gaussian_complex_Ioi hβ]

/-- the exact median formula -/
lemma med (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hνk : ν ≤ k) (hk : k + ν ≤ N) (τ : ℂ)
    (hτ : 0 < τ.im) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < Real.pi / 2)
    (hr1 : 0 < (cexp (-((Real.pi / 2 + ε : ℝ) * I)) * τ).re)
    (hr2 : 0 < (cexp (-((Real.pi / 2 - ε : ℝ) * I)) * τ).re) :
    IntegrableOn (laplaceIntegrand (3 / 2 - ν) (Bf ν N k) (Real.pi / 2 + ε) τ) (Ioi 0) ∧
    IntegrableOn (laplaceIntegrand (3 / 2 - ν) (Bf ν N k) (Real.pi / 2 - ε) τ) (Ioi 0) ∧
    EIreg ν N k τ = (borelSum (3 / 2 - ν) (Bf ν N k) (Real.pi / 2 + ε) τ +
      borelSum (3 / 2 - ν) (Bf ν N k) (Real.pi / 2 - ε) τ) / 2 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpp := Real.pi_pos
  obtain ⟨hb1, hl1, hg1⟩ := ray τ hτ (Real.pi / 2 + ε) (by linarith) (by linarith) hr1
  obtain ⟨hb2, hl2, hg2⟩ := ray τ hτ (Real.pi / 2 - ε) (by linarith) (by linarith) hr2
  obtain ⟨r, z1, z2, hr0, hz1, hz2, hrr, hz1n, hz2n⟩ := zdat N hN ε h0 h1
  unfold borelSum
  rw [lap_int ν hν _ _ (by linarith) (by linarith), lap_int ν hν _ _ (by linarith) (by linarith)]
  have hi1 := lap_intble ν hν (Bf ν N k) (Real.pi / 2 + ε) (by linarith) (by linarith) τ
  have hi2 := lap_intble ν hν (Bf ν N k) (Real.pi / 2 - ε) (by linarith) (by linarith) τ
  have hl10 := exp_ne_zero (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I)
  have hl20 := exp_ne_zero (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I)
  generalize cexp (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I) = l1 at *
  generalize cexp (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I) = l2 at *
  have hz1s : z1 ^ 2 = 2 * Real.pi * I / N * l1 ^ 2 := by rw [hz1, mul_pow, hrr]
  have hz2s : z2 ^ 2 = 2 * Real.pi * I / N * l2 ^ 2 := by rw [hz2, neg_sq, mul_pow, hrr]
  refine ⟨hi1 (Bint ν N k hN hν hk l1 z1 _ hz1s hz1n hb1),
    hi2 (Bint ν N k hN hν hk l2 z2 _ hz2s hz2n hb2), ?_⟩
  have hz10 : z1 ≠ 0 := by rintro rfl; simp at hz1n
  have hz20 : z2 ≠ 0 := by rintro rfl; simp at hz2n
  set β1 := l1 ^ 2 / τ with hβ1
  set β2 := l2 ^ 2 / τ with hβ2
  have hX1 : z1 ^ 2 = 4 * β1 * (Real.pi * I * τ / (2 * N)) := by
    rw [hz1s, hβ1]; field_simp; ring
  have hX2 : z2 ^ 2 = 4 * β2 * (Real.pi * I * τ / (2 * N)) := by
    rw [hz2s, hβ2]; field_simp; ring
  have hs : l1 * z1 / β1 + l2 * z2 / β2 = 0 := by
    rw [hβ1, hβ2, hz1, hz2]; field_simp; ring
  have hgF := gaussF l1 l2 z1 z2 β1 β2 _ hb1 hb2 hX1 hX2 hs
  have hK : l1 * ((Real.pi / β1) ^ (1 / 2 : ℂ) / 2) + l2 * ((Real.pi / β2) ^ (1 / 2 : ℂ) / 2) =
      (Real.sqrt Real.pi : ℂ) * τ ^ (1 / 2 : ℂ) := by
    rw [← sqrtpi]; linear_combination hg1 / 2 + hg2 / 2
  rw [hK] at hgF
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsp2 : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hEI : EIreg ν N k τ = EI' ν N k τ - if ν = 0 then I / (Real.pi * τ) else 0 := rfl
  rw [hEI]
  interval_cases ν
  · -- ν = 0
    have hco := core 0 N k hN (by omega) hνk hk τ hτ z1 z2 β1 β2 (l1 ^ 3 / z1) (l2 ^ 3 / z2)
      (τ / 2 * ((Real.sqrt Real.pi : ℂ) * τ ^ (1 / 2 : ℂ))) hb1 hb2 hz1n hz2n (by
        intro a
        have hM := gaussM l1 l2 z1 z2 β1 β2 (l1 ^ 3 / z1) (l2 ^ 3 / z2) (τ / 2) hb1 hb2
          (by rw [hβ1, hβ2, hz1, hz2]; field_simp; ring)
          (by rw [hβ1]; field_simp) (by rw [hβ2]; field_simp) a
        simp only [Nat.sub_zero, pow_one]
        rw [hM, hgF]; ring)
    rw [side0 N k hN (by omega) l1 z1 β1 hz1s hz1n hb1, side0 N k hN (by omega) l2 z2 β2 hz2s hz2n hb2]
    set I1 := ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 0) * (cexp (-β1 * u ^ 2) * V 0 N k (z1 * u))
    set I2 := ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 0) * (cexp (-β2 * u ^ 2) * V 0 N k (z2 * u))
    have hp1 : τ ^ (-(((3 / 2 - ((0 : ℕ) : ℝ) : ℝ)) : ℂ)) * (τ * τ ^ (1 / 2 : ℂ)) = 1 := by
      have e : τ * τ ^ (1 / 2 : ℂ) = τ ^ (3 / 2 : ℂ) := by
        nth_rewrite 1 [← cpow_one τ]
        rw [← cpow_add _ _ hτ0]; norm_num
      rw [e, ← cpow_add _ _ hτ0]
      have : (-(((3 / 2 - ((0 : ℕ) : ℝ) : ℝ)) : ℂ)) + 3 / 2 = 0 := by push_cast; ring
      rw [this, cpow_zero]
    set T := τ ^ (-(((3 / 2 - ((0 : ℕ) : ℝ) : ℝ)) : ℂ))
    set t := τ ^ (1 / 2 : ℂ)
    set g1 := ((Real.pi : ℂ) / β1) ^ (1 / 2 : ℂ)
    set g2 := ((Real.pi : ℂ) / β2) ^ (1 / 2 : ℂ)
    set s := (Real.sqrt Real.pi : ℂ)
    have e1 : 2 * l1 ^ (2 * (1 - 0) + 1) * (2 / s / z1 * I1 + 2 / s / (N * z1 ^ 2) * (g1 / 2)) =
        4 / s * (l1 ^ 3 / z1 * I1) + 2 / s / (2 * Real.pi * I) * (l1 * g1) := by
      rw [hz1s]; simp only [Nat.sub_zero, mul_one]
      field_simp
      ring
    have e2 : 2 * l2 ^ (2 * (1 - 0) + 1) * (2 / s / z2 * I2 + 2 / s / (N * z2 ^ 2) * (g2 / 2)) =
        4 / s * (l2 ^ 3 / z2 * I2) + 2 / s / (2 * Real.pi * I) * (l2 * g2) := by
      rw [hz2s]; simp only [Nat.sub_zero, mul_one]
      field_simp
      ring
    rw [e1, e2]
    have e3 : (T * (4 / s * (l1 ^ 3 / z1 * I1) + 2 / s / (2 * Real.pi * I) * (l1 * g1)) +
        T * (4 / s * (l2 ^ 3 / z2 * I2) + 2 / s / (2 * Real.pi * I) * (l2 * g2))) / 2 =
        T * (2 / s * (l1 ^ 3 / z1 * I1 + l2 ^ 3 / z2 * I2) +
          2 / s / (2 * Real.pi * I) * (l1 * (g1 / 2) + l2 * (g2 / 2))) := by ring
    rw [e3, hco, hK, if_pos rfl]
    have hT : T * t = 1 / τ := by
      rw [eq_div_iff hτ0]; linear_combination hp1
    have e4 : T * (2 / s * (τ / 2 * (s * t) * EI' 0 N k τ) + 2 / s / (2 * Real.pi * I) * (s * t)) =
        (T * t) * (τ * EI' 0 N k τ + 1 / (Real.pi * I)) := by
      field_simp
    rw [e4, hT, one_div_mul_eq_div, add_div, mul_div_cancel_left₀ _ hτ0, sub_eq_add_neg]
    congr 1
    field_simp
    simp
  · -- ν = 1
    have hco := core 1 N k hN (by omega) hνk hk τ hτ z1 z2 β1 β2 l1 l2
      ((Real.sqrt Real.pi : ℂ) * τ ^ (1 / 2 : ℂ)) hb1 hb2 hz1n hz2n (by
        intro a
        simp only [Nat.sub_self, pow_zero, one_mul]
        exact hgF a)
    rw [side1 N k hN hk l1 z1 β1 hz1s hz1n, side1 N k hN hk l2 z2 β2 hz2s hz2n]
    set I1 := ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 1) * (cexp (-β1 * u ^ 2) * V 1 N k (z1 * u))
    set I2 := ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 - 1) * (cexp (-β2 * u ^ 2) * V 1 N k (z2 * u))
    have hp1 : τ ^ (-(((3 / 2 - ((1 : ℕ) : ℝ) : ℝ)) : ℂ)) * τ ^ (1 / 2 : ℂ) = 1 := by
      rw [← cpow_add _ _ hτ0]
      have : (-(((3 / 2 - ((1 : ℕ) : ℝ) : ℝ)) : ℂ)) + 1 / 2 = 0 := by push_cast; ring
      rw [this, cpow_zero]
    set T := τ ^ (-(((3 / 2 - ((1 : ℕ) : ℝ) : ℝ)) : ℂ))
    set t := τ ^ (1 / 2 : ℂ)
    set s := (Real.sqrt Real.pi : ℂ)
    have e3 : (T * (2 * l1 ^ (2 * (1 - 1) + 1) * (1 / s * I1)) +
        T * (2 * l2 ^ (2 * (1 - 1) + 1) * (1 / s * I2))) / 2 = T / s * (l1 * I1 + l2 * I2) := by
      simp only [Nat.sub_self, mul_zero, zero_add, pow_one]; ring
    rw [e3, hco, if_neg one_ne_zero, sub_zero]
    have e4 : T / s * (s * t * EI' 1 N k τ) = (T * t) * EI' 1 N k τ := by field_simp
    rw [e4, hp1, one_mul]

/-- even moments of a Gaussian on a ray -/
lemma momI (β : ℂ) (hβ : 0 < β.re) (n : ℕ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ n * cexp (-β * u ^ 2)) (Ioi 0) := by
  have h := gdom β hβ n 1 (fun u : ℝ => (u : ℂ) ^ n) (by fun_prop) (by
    intro u hu
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu, one_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hu.le (by linarith [Real.add_one_le_exp u]) n)
  exact h.congr_fun (fun u _ => mul_comm _ _) measurableSet_Ioi

lemma momS (β : ℂ) (hβ : 0 < β.re) (n : ℕ) :
    2 * β * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (n + 1)) * cexp (-β * u ^ 2)) =
      (2 * n + 1) * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * n) * cexp (-β * u ^ 2) := by
  have h0 := momI β hβ (2 * n)
  have h1 := momI β hβ (2 * n + 1)
  have h2 := momI β hβ (2 * (n + 1))
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ) ^ (2 * n + 1) * cexp (-β * u ^ 2))
      ((2 * n + 1) * ((u : ℂ) ^ (2 * n) * cexp (-β * u ^ 2)) +
        (-(2 * β)) * ((u : ℂ) ^ (2 * (n + 1)) * cexp (-β * u ^ 2))) u := by
    intro u
    have e1 : HasDerivAt (fun u : ℂ => -β * u ^ 2) (-β * (2 * u)) (u : ℂ) := by
      have a1 := (hasDerivAt_pow 2 (u : ℂ)).const_mul (-β)
      refine a1.congr_deriv ?_
      simp
    have e2 := (hasDerivAt_pow (2 * n + 1) (u : ℂ)).fun_mul e1.cexp
    refine e2.comp_ofReal.congr_deriv ?_
    push_cast
    ring
  have hi : IntegrableOn (fun u : ℝ => (2 * n + 1 : ℂ) * ((u : ℂ) ^ (2 * n) * cexp (-β * u ^ 2)) +
        (-(2 * β)) * ((u : ℂ) ^ (2 * (n + 1)) * cexp (-β * u ^ 2))) (Ioi 0) :=
    (h0.const_mul _).add (h2.const_mul _)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ => hd u) hi h1
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi ht
  rw [integral_add (h0.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul] at this
  simp only [ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_mul, sub_zero] at this
  linear_combination -this

lemma mom (β l τ : ℂ) (hβ : 0 < β.re) (hl : l ^ 2 = β * τ)
    (hb : l * (Real.pi / β) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * τ ^ (1 / 2 : ℂ)) (n : ℕ) :
    2 * l ^ (2 * n + 1) * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * n) * cexp (-β * u ^ 2)) =
      Complex.Gamma (n + 1 / 2) * τ ^ n * τ ^ (1 / 2 : ℂ) := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  induction n with
  | zero =>
    have := integral_gaussian_complex_Ioi hβ
    simp only [mul_zero, pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, mul_one]
    rw [this, Complex.Gamma_one_half_eq, ← hb]; ring
  | succ n ih =>
    have h := momS β hβ n
    have hG : Complex.Gamma ((n + 1 : ℕ) + 1 / 2) = (n + 1 / 2) * Complex.Gamma (n + 1 / 2) := by
      rw [← Complex.Gamma_add_one]
      · congr 1; push_cast; ring
      · intro h0
        have := congrArg Complex.re h0
        simp at this
        have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    rw [hG]
    have e : 2 * l ^ (2 * (n + 1) + 1) *
        (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (n + 1)) * cexp (-β * u ^ 2)) =
        l ^ (2 * n + 1) * τ * (2 * β *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (n + 1)) * cexp (-β * u ^ 2)) := by
      have : l ^ (2 * (n + 1) + 1) = l ^ (2 * n + 1) * l ^ 2 := by ring
      rw [this, hl]; ring
    rw [e, h]
    linear_combination (n + 1 / 2) * τ * ih

/-- Taylor remainder along a ray, global bound -/
lemma rem (B : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : HasFPowerSeriesAt B p 0)
    (l : ℂ) (hl : ‖l‖ = 1) (q : ℕ) (C : ℝ)
    (hC : ∀ u : ℝ, 0 < u → ‖(u : ℂ) ^ (2 * q) * B (u ^ 2 * l ^ 2)‖ ≤ C * Real.exp (u ^ 2)) (L : ℕ) :
    ∃ C' : ℝ, ∀ u : ℝ, 0 < u →
      ‖B (u ^ 2 * l ^ 2) - ∑ j ∈ Finset.range L, p.coeff j * (u ^ 2 * l ^ 2) ^ j‖ ≤
        C' * u ^ (2 * L) * Real.exp (u ^ 2) := by
  have h1 := hp.isBigO_sub_partialSum_pow L
  obtain ⟨C1, hC1⟩ := h1.bound
  rw [Metric.eventually_nhds_iff] at hC1
  obtain ⟨r, hr, hC1⟩ := hC1
  have hps : ∀ y : ℂ, p.partialSum L y = ∑ j ∈ Finset.range L, p.coeff j * y ^ j := by
    intro y
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  set s := Real.sqrt (r / 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  have hn : ∀ u : ℝ, 0 < u → ‖(u : ℂ) ^ 2 * l ^ 2‖ = u ^ 2 := by
    intro u hu
    rw [norm_mul, norm_pow, norm_pow, hl, norm_real, Real.norm_eq_abs, abs_of_pos hu]; ring
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 1 one_pos)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨|C1| + C / (s ^ (2 * q) * s ^ (2 * L)) +
    ∑ j ∈ Finset.range L, ‖p.coeff j‖ * (s ^ 2) ^ j / s ^ (2 * L), fun u hu => ?_⟩
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range L, ‖p.coeff j‖ * (s ^ 2) ^ j / s ^ (2 * L) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have he : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  rcases lt_or_ge u s with h | h
  · have hlt : u ^ 2 < r := by nlinarith
    have := @hC1 (u ^ 2 * l ^ 2) (by rw [dist_zero_right, hn u hu]; exact hlt)
    rw [zero_add, hps, norm_pow, norm_norm, hn u hu, ← pow_mul] at this
    refine this.trans ?_
    have h3 : C1 * u ^ (2 * L) ≤ |C1| * u ^ (2 * L) * Real.exp (u ^ 2) := by
      calc C1 * u ^ (2 * L) ≤ |C1| * u ^ (2 * L) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) he
    refine h3.trans ?_
    gcongr
    have : 0 ≤ C / (s ^ (2 * q) * s ^ (2 * L)) := by positivity
    linarith
  · have h4 : ‖B (u ^ 2 * l ^ 2)‖ ≤
        C / (s ^ (2 * q) * s ^ (2 * L)) * u ^ (2 * L) * Real.exp (u ^ 2) := by
      have h5 := hC u hu
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu] at h5
      have h6 : s ^ (2 * q) ≤ u ^ (2 * q) := pow_le_pow_left₀ hs0.le h _
      have h7 : s ^ (2 * L) ≤ u ^ (2 * L) := pow_le_pow_left₀ hs0.le h _
      have h8 : s ^ (2 * q) * ‖B (u ^ 2 * l ^ 2)‖ ≤ C * Real.exp (u ^ 2) :=
        (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans h5
      have h9 : ‖B (u ^ 2 * l ^ 2)‖ ≤ C * Real.exp (u ^ 2) / s ^ (2 * q) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h9.trans ?_
      have : C / (s ^ (2 * q) * s ^ (2 * L)) * u ^ (2 * L) * Real.exp (u ^ 2) =
          C * Real.exp (u ^ 2) / s ^ (2 * q) * (u ^ (2 * L) / s ^ (2 * L)) := by
        field_simp
      rw [this]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 h7)
    have h5 : ‖∑ j ∈ Finset.range L, p.coeff j * (u ^ 2 * l ^ 2) ^ j‖ ≤
        (∑ j ∈ Finset.range L, ‖p.coeff j‖ * (s ^ 2) ^ j / s ^ (2 * L)) * u ^ (2 * L) *
          Real.exp (u ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) he)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_pow, hn u hu]
      have hj' := Finset.mem_range.1 hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj'
      have h6 : s ^ (2 * (d + 1)) ≤ u ^ (2 * (d + 1)) := pow_le_pow_left₀ hs0.le h _
      rw [mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have e1 : (u ^ 2) ^ j * s ^ (2 * (j + d + 1)) = ((u ^ 2) ^ j * (s ^ 2) ^ j) * s ^ (2 * (d + 1)) := by
        ring
      have e2 : (s ^ 2) ^ j * u ^ (2 * (j + d + 1)) = ((u ^ 2) ^ j * (s ^ 2) ^ j) * u ^ (2 * (d + 1)) := by
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans ?_)
    have : 0 ≤ |C1| * u ^ (2 * L) * Real.exp (u ^ 2) := by positivity
    linarith

/-- Watson's lemma on a ray -/
lemma watson (B : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : HasFPowerSeriesAt B p 0)
    (l : ℂ) (hl : ‖l‖ = 1) (q : ℕ) (C : ℝ)
    (hcont : ContinuousOn (fun u : ℝ => B (u ^ 2 * l ^ 2)) (Ioi 0))
    (hC : ∀ u : ℝ, 0 < u → ‖(u : ℂ) ^ (2 * q) * B (u ^ 2 * l ^ 2)‖ ≤ C * Real.exp (u ^ 2))
    (L : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ C' : ℝ, ∀ β τ : ℂ, τ ≠ 0 → l ^ 2 = β * τ →
      l * (Real.pi / β) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * τ ^ (1 / 2 : ℂ) →
      d / ‖τ‖ ≤ β.re → ‖τ‖ ≤ d / 2 →
      ‖τ ^ (-((q : ℂ) + 1 / 2)) * (2 * l ^ (2 * q + 1) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * B (u ^ 2 * l ^ 2))) -
        ∑ j ∈ Finset.range L, Complex.Gamma (j + ((q : ℂ) + 1 / 2)) * p.coeff j * τ ^ j‖ ≤
        C' * ‖τ‖ ^ L := by
  obtain ⟨C1, hC1⟩ := rem B p hp l hl q C hC L
  refine ⟨2 * (C1 * ((d / 2) ^ (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2) * (1 / 2) *
    Real.Gamma ((((2 * (q + L) : ℕ) : ℝ) + 1) / 2))), fun β τ hτ0 hl2 hb hβ hτ => ?_⟩
  have hnτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hβ2 : 2 ≤ β.re := by
    refine le_trans ?_ hβ
    rw [le_div_iff₀ hnτ]; linarith
  have hβ0 : 0 < β.re := by linarith
  set R : ℝ → ℂ := fun u => B (u ^ 2 * l ^ 2) -
    ∑ j ∈ Finset.range L, p.coeff j * (u ^ 2 * l ^ 2) ^ j with hR
  -- real majorant
  have hmaj : ∀ u ∈ Ioi (0 : ℝ), ‖(u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)‖ ≤
      C1 * (u ^ ((2 * (q + L) : ℕ) : ℝ) * Real.exp (-(β.re / 2) * u ^ (2 : ℝ))) := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have h1 := hC1 u hu'
    have h2 : ‖cexp (-β * u ^ 2)‖ = Real.exp (-β.re * u ^ 2) := by
      rw [norm_exp]; congr 1
      rw [← ofReal_pow, re_mul_ofReal]; simp
    rw [norm_mul, norm_mul, h2, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu',
      Real.rpow_natCast, Real.rpow_two]
    have h3 : Real.exp (-β.re * u ^ 2) * Real.exp (u ^ 2) ≤ Real.exp (-(β.re / 2) * u ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg u]
    have hC1' : 0 ≤ C1 := by
      have := (norm_nonneg _).trans (hC1 1 one_pos)
      have h4 : C1 * 1 ^ (2 * L) * Real.exp (1 ^ 2) = C1 * Real.exp 1 := by simp
      rw [h4] at this
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    calc u ^ (2 * q) * (Real.exp (-β.re * u ^ 2) * ‖R u‖)
        ≤ u ^ (2 * q) * (Real.exp (-β.re * u ^ 2) * (C1 * u ^ (2 * L) * Real.exp (u ^ 2))) := by
          gcongr
      _ = C1 * (u ^ (2 * (q + L)) * (Real.exp (-β.re * u ^ 2) * Real.exp (u ^ 2))) := by ring
      _ ≤ _ := by gcongr
  have hmi : IntegrableOn (fun u : ℝ => C1 * (u ^ ((2 * (q + L) : ℕ) : ℝ) *
      Real.exp (-(β.re / 2) * u ^ (2 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by
      have : (0 : ℝ) ≤ ((2 * (q + L) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith) two_pos (by linarith)).const_mul _
  have hRc : ContinuousOn R (Ioi 0) := by
    refine hcont.sub (Continuous.continuousOn ?_)
    fun_prop
  have hRi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)) (Ioi 0) := by
    refine Integrable.mono' hmi ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (by fun_prop : Continuous fun u : ℝ => (u : ℂ) ^ (2 * q)).continuousOn.mul
        ((by fun_prop : Continuous fun u : ℝ => cexp (-β * u ^ 2)).continuousOn.mul hRc)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hmaj u hu
  have hmono : ∀ j : ℕ, IntegrableOn (fun u : ℝ => p.coeff j * l ^ (2 * j) *
      ((u : ℂ) ^ (2 * (q + j)) * cexp (-β * u ^ 2))) (Ioi 0) :=
    fun j => (momI β hβ0 _).const_mul _
  have hsplit : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * B (u ^ 2 * l ^ 2))) =
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)) +
      ∑ j ∈ Finset.range L, p.coeff j * l ^ (2 * j) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (q + j)) * cexp (-β * u ^ 2) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ => hmono j),
      ← integral_add hRi (integrable_finsetSum _ fun j _ => hmono j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hR]
    have : ∑ j ∈ Finset.range L, p.coeff j * l ^ (2 * j) *
        ((u : ℂ) ^ (2 * (q + j)) * cexp (-β * u ^ 2)) = (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) *
          ∑ j ∈ Finset.range L, p.coeff j * (u ^ 2 * l ^ 2) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hpow : τ ^ (-((q : ℂ) + 1 / 2)) * (τ ^ q * τ ^ (1 / 2 : ℂ)) = 1 := by
    rw [← cpow_natCast, ← cpow_add _ _ hτ0, ← cpow_add _ _ hτ0, neg_add_cancel, cpow_zero]
  have hmain : τ ^ (-((q : ℂ) + 1 / 2)) * (2 * l ^ (2 * q + 1) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * B (u ^ 2 * l ^ 2))) -
        ∑ j ∈ Finset.range L, Complex.Gamma (j + ((q : ℂ) + 1 / 2)) * p.coeff j * τ ^ j =
      τ ^ (-((q : ℂ) + 1 / 2)) * (2 * l ^ (2 * q + 1) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)) := by
    rw [hsplit, mul_add, mul_add, add_sub_assoc, add_eq_left, sub_eq_zero, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := mom β l τ hβ0 hl2 hb (q + j)
    have e : 2 * l ^ (2 * q + 1) * (p.coeff j * l ^ (2 * j) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (q + j)) * cexp (-β * u ^ 2)) =
        p.coeff j * (2 * l ^ (2 * (q + j) + 1) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (q + j)) * cexp (-β * u ^ 2)) := by ring
    rw [e, h]
    have e2 : ((q + j : ℕ) : ℂ) + 1 / 2 = j + ((q : ℂ) + 1 / 2) := by push_cast; ring
    rw [e2]
    linear_combination p.coeff j * Complex.Gamma (j + ((q : ℂ) + 1 / 2)) * τ ^ j * hpow
  rw [hmain, norm_mul, norm_mul, norm_mul, norm_pow, hl, one_pow, mul_one, norm_ofNat]
  have hI : ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)‖ ≤
      C1 * ((β.re / 2) ^ (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2) * (1 / 2) *
        Real.Gamma ((((2 * (q + L) : ℕ) : ℝ) + 1) / 2)) := by
    refine (norm_integral_le_of_norm_le hmi ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hmaj u hu
    · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos (by
        have : (0 : ℝ) ≤ ((2 * (q + L) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith) (by linarith)]
  have hC1' : 0 ≤ C1 := by
    have := (norm_nonneg _).trans (hC1 1 one_pos)
    have h4 : C1 * 1 ^ (2 * L) * Real.exp (1 ^ 2) = C1 * Real.exp 1 := by simp
    rw [h4] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hG : 0 < Real.Gamma ((((2 * (q + L) : ℕ) : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hN1 : ‖τ ^ (-((q : ℂ) + 1 / 2))‖ = ‖τ‖ ^ (-((q : ℝ) + 1 / 2)) := by
    have : (-((q : ℂ) + 1 / 2)) = ((-((q : ℝ) + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_real]
  have hP : (β.re / 2) ^ (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2) ≤
      (d / 2) ^ (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2) * ‖τ‖ ^ ((q : ℝ) + L + 1 / 2) := by
    have e1 : (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2) = -((q : ℝ) + L + 1 / 2) := by push_cast; ring
    rw [e1]
    have h1 : d / 2 * ‖τ‖⁻¹ ≤ β.re / 2 := by
      have : d / 2 * ‖τ‖⁻¹ = d / ‖τ‖ / 2 := by field_simp
      rw [this]; linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by
      have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      linarith)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.rpow_neg hnτ.le, inv_inv]
  rw [hN1]
  have hfin : ‖τ‖ ^ (-((q : ℝ) + 1 / 2)) * ‖τ‖ ^ ((q : ℝ) + L + 1 / 2) = ‖τ‖ ^ L := by
    rw [← Real.rpow_add hnτ, ← Real.rpow_natCast]; congr 1; ring
  set K := Real.Gamma ((((2 * (q + L) : ℕ) : ℝ) + 1) / 2)
  set A := (d / 2) ^ (-(((2 * (q + L) : ℕ) : ℝ) + 1) / 2)
  calc ‖τ‖ ^ (-((q : ℝ) + 1 / 2)) * (2 *
        ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * q) * (cexp (-β * u ^ 2) * R u)‖)
      ≤ ‖τ‖ ^ (-((q : ℝ) + 1 / 2)) * (2 * (C1 * ((A * ‖τ‖ ^ ((q : ℝ) + L + 1 / 2)) * (1 / 2) * K))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI.trans ?_) two_pos.le)
          (by positivity)
        gcongr
    _ = 2 * (C1 * (A * (1 / 2) * K)) *
        (‖τ‖ ^ (-((q : ℝ) + 1 / 2)) * ‖τ‖ ^ ((q : ℝ) + L + 1 / 2)) := by ring
    _ = _ := by rw [hfin]
lemma inv_re_bound (w : ℂ) (d : ℝ) (τ : ℂ) (hn : ‖w‖ = ‖τ‖) (hτ : 0 < ‖τ‖) (h : d * ‖τ‖ ≤ w.re) :
    d / ‖τ‖ ≤ (w⁻¹).re := by
  rw [inv_re, normSq_eq_norm_sq, hn, div_le_div_iff₀ hτ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h hτ.le]

/-- the asymptotic expansion -/
lemma asym (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hνk : ν ≤ k) (hk : k + ν ≤ N)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : HasFPowerSeriesAt (Bf ν N k) p 0) :
    IsAsymptoticExpansion (EIreg ν N k)
      (fun j => Complex.Gamma (j + (((3 / 2 - ν : ℝ)) : ℂ)) * p.coeff j) := by
  intro δ hδ L
  have hpi3 := Real.pi_gt_three
  set ε : ℝ := min 1 (δ / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / 4 := min_le_right _ _
  have hεp : ε < Real.pi / 2 := by linarith
  have hsin : Real.sin ε ≤ ε := Real.sin_le hε0.le
  have hsin0 : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  have hcos : 1 / 2 ≤ Real.cos ε := by
    have := Real.one_sub_sq_div_two_le_cos (x := ε)
    nlinarith
  have hre1 : ∀ τ : ℂ, δ * ‖τ‖ ≤ τ.im → δ / 4 * ‖τ‖ ≤ (cexp (-((Real.pi / 2 + ε : ℝ) * I)) * τ).re := by
    intro τ h
    have e : (cexp (-((Real.pi / 2 + ε : ℝ) * I)) * τ).re = Real.cos ε * τ.im - Real.sin ε * τ.re := by
      rw [← neg_mul, ← ofReal_neg, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
        Real.sin_neg, add_comm, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
    rw [e]
    have h1 := (abs_le.1 (abs_re_le_norm τ)).2
    have h0 := norm_nonneg τ
    have h2 : Real.sin ε * τ.re ≤ δ / 4 * ‖τ‖ :=
      (mul_le_mul_of_nonneg_left h1 hsin0).trans
        (mul_le_mul_of_nonneg_right (hsin.trans hε2) h0)
    have h3 : 1 / 2 * (δ * ‖τ‖) ≤ Real.cos ε * τ.im :=
      mul_le_mul hcos h (by positivity) (by linarith)
    linarith
  have hre2 : ∀ τ : ℂ, δ * ‖τ‖ ≤ τ.im → δ / 4 * ‖τ‖ ≤ (cexp (-((Real.pi / 2 - ε : ℝ) * I)) * τ).re := by
    intro τ h
    have e : (cexp (-((Real.pi / 2 - ε : ℝ) * I)) * τ).re = Real.cos ε * τ.im + Real.sin ε * τ.re := by
      rw [← neg_mul, ← ofReal_neg, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
        Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
    rw [e]
    have h1 := (abs_le.1 (abs_re_le_norm τ)).1
    have h0 := norm_nonneg τ
    have h2 : -(δ / 4 * ‖τ‖) ≤ Real.sin ε * τ.re := by
      have a1 := mul_le_mul_of_nonneg_left h1 hsin0
      have a2 := mul_le_mul_of_nonneg_right (hsin.trans hε2) h0
      linarith
    have h3 : 1 / 2 * (δ * ‖τ‖) ≤ Real.cos ε * τ.im :=
      mul_le_mul hcos h (by positivity) (by linarith)
    linarith
  obtain ⟨r, z1, z2, hr0, hz1, hz2, hrr, hz1n, hz2n⟩ := zdat N hN ε hε0 hεp
  have hz1s : z1 ^ 2 = 2 * Real.pi * I / N * cexp (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I) ^ 2 := by
    rw [hz1, mul_pow, hrr]
  have hz2s : z2 ^ 2 = 2 * Real.pi * I / N * cexp (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I) ^ 2 := by
    rw [hz2, neg_sq, mul_pow, hrr]
  have hnl : ∀ θ : ℝ, ‖cexp ((θ : ℂ) / 2 * I)‖ = 1 := by
    intro θ
    have : (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have hE : ∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, C * Real.exp u ≤ (C * Real.exp 1) * Real.exp (u ^ 2) := by
    intro C hC u
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith [sq_nonneg (u - 1)]
  have hray : ∀ l z : ℂ, ‖l‖ = 1 → z ^ 2 = 2 * Real.pi * I / N * l ^ 2 → z.re < 0 →
      ∃ C' : ℝ, ∀ β τ : ℂ, τ ≠ 0 → l ^ 2 = β * τ →
      l * (Real.pi / β) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * τ ^ (1 / 2 : ℂ) →
      δ / 4 / ‖τ‖ ≤ β.re → ‖τ‖ ≤ δ / 4 / 2 →
      ‖τ ^ (-(((1 - ν : ℕ) : ℂ) + 1 / 2)) * (2 * l ^ (2 * (1 - ν) + 1) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * (1 - ν)) * (cexp (-β * u ^ 2) * Bf ν N k (u ^ 2 * l ^ 2))) -
        ∑ j ∈ Finset.range L, Complex.Gamma (j + (((1 - ν : ℕ) : ℂ) + 1 / 2)) * p.coeff j * τ ^ j‖ ≤
        C' * ‖τ‖ ^ L := by
    intro l z hl hz2 hz
    obtain ⟨_, hc, C, hC⟩ := Bray ν N k hN hν hk l z hz2 hz
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 1 one_pos))
      (Real.exp_pos _)
    exact watson (Bf ν N k) p hp l hl (1 - ν) (C * Real.exp 1) hc
      (fun u hu => (hC u hu).trans (hE C hC0 u)) L (δ / 4) (by positivity)
  obtain ⟨C1, hC1⟩ := hray _ z1 (hnl _) hz1s hz1n
  obtain ⟨C2, hC2⟩ := hray _ z2 (hnl _) hz2s hz2n
  have hη : (((3 / 2 - ν : ℝ)) : ℂ) = ((1 - ν : ℕ) : ℂ) + 1 / 2 := by
    interval_cases ν <;> norm_num
  refine Asymptotics.IsBigO.of_bound ((C1 + C2) / 2) ?_
  rw [eventually_inf_principal]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < δ / 4 / 2 by positivity)] with τ hτb hτs
  obtain ⟨hτ, hτδ⟩ := hτs
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hnτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hτs : ‖τ‖ ≤ δ / 4 / 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hτb; exact hτb.le
  have hp1 : 0 < (cexp (-((Real.pi / 2 + ε : ℝ) * I)) * τ).re :=
    lt_of_lt_of_le (by positivity) (hre1 τ hτδ)
  have hp2 : 0 < (cexp (-((Real.pi / 2 - ε : ℝ) * I)) * τ).re :=
    lt_of_lt_of_le (by positivity) (hre2 τ hτδ)
  obtain ⟨_, hl1, hg1⟩ := ray τ hτ (Real.pi / 2 + ε) (by linarith) (by linarith) hp1
  obtain ⟨_, hl2, hg2⟩ := ray τ hτ (Real.pi / 2 - ε) (by linarith) (by linarith) hp2
  have hb : ∀ θ : ℝ, δ / 4 * ‖τ‖ ≤ (cexp (-(θ * I)) * τ).re →
      δ / 4 / ‖τ‖ ≤ (cexp ((θ : ℂ) / 2 * I) ^ 2 / τ).re := by
    intro θ h
    have : cexp ((θ : ℂ) / 2 * I) ^ 2 / τ = (cexp (-(θ * I)) * τ)⁻¹ := by
      rw [mul_inv, exp_neg, inv_inv, div_eq_mul_inv, ← exp_nat_mul]; congr 2; push_cast; ring
    rw [this]
    refine inv_re_bound _ _ _ ?_ hnτ h
    rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have w1 := hC1 _ τ hτ0 hl1 hg1 (hb _ (hre1 τ hτδ)) hτs
  have w2 := hC2 _ τ hτ0 hl2 hg2 (hb _ (hre2 τ hτδ)) hτs
  rw [(med ν N k hN hν hνk hk τ hτ ε hε0 hεp hp1 hp2).2.2]
  unfold borelSum
  rw [lap_int ν hν _ _ (by linarith) (by linarith), lap_int ν hν _ _ (by linarith) (by linarith), hη]
  rw [norm_pow]
  generalize τ ^ (-(((1 - ν : ℕ) : ℂ) + 1 / 2)) * (2 * cexp (((Real.pi / 2 + ε : ℝ) : ℂ) / 2 * I) ^
    (2 * (1 - ν) + 1) * _) = A1 at w1 ⊢
  generalize τ ^ (-(((1 - ν : ℕ) : ℂ) + 1 / 2)) * (2 * cexp (((Real.pi / 2 - ε : ℝ) : ℂ) / 2 * I) ^
    (2 * (1 - ν) + 1) * _) = A2 at w2 ⊢
  set S := ∑ j ∈ Finset.range L, Complex.Gamma (j + (((1 - ν : ℕ) : ℂ) + 1 / 2)) * p.coeff j * τ ^ j
  have e : (A1 + A2) / 2 - S = (1 / 2 : ℂ) * ((A1 - S) + (A2 - S)) := by ring
  rw [e, norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  have := norm_add_le (A1 - S) (A2 - S)
  nlinarith

lemma IRT (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (Real.pi * I * (m : ℂ) ^ 2 / (2 * N)) ^ (1 / 2 : ℂ) * (2 * I * N) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * m * I := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hsp := Real.sqrt_pos.2 hπ
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have e1 : (Real.pi * I * (m : ℂ) ^ 2 / (2 * N)) = ((Real.pi * m ^ 2 / (2 * N) : ℝ) : ℂ) * I := by
    push_cast; field_simp
  have e2 : (2 * I * N : ℂ) = ((2 * N : ℝ) : ℂ) * I := by push_cast; ring
  have hp1 : 0 < Real.pi * (m : ℝ) ^ 2 / (2 * N) := by positivity
  have hp2 : (0 : ℝ) < 2 * N := by positivity
  rw [e1, e2, cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hp1.ne') I_ne_zero),
    cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hp2.ne') I_ne_zero),
    Complex.log_ofReal_mul hp1 I_ne_zero, Complex.log_ofReal_mul hp2 I_ne_zero, ← exp_add]
  have hlog : Real.log (Real.pi * (m : ℝ) ^ 2 / (2 * N)) + Real.log (2 * N) =
      2 * Real.log (Real.sqrt Real.pi * m) := by
    rw [← Real.log_mul hp1.ne' hp2.ne']
    have : Real.pi * (m : ℝ) ^ 2 / (2 * N) * (2 * N) = (Real.sqrt Real.pi * m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hπ.le]; field_simp
    rw [this, Real.log_pow]; norm_num
  have hlog' : (Real.log (Real.pi * (m : ℝ) ^ 2 / (2 * N)) : ℂ) + (Real.log (2 * N) : ℂ) =
      2 * (Real.log (Real.sqrt Real.pi * m) : ℂ) := by exact_mod_cast hlog
  have e3 : ((Real.log (Real.pi * (m : ℝ) ^ 2 / (2 * N)) : ℂ) + Complex.log I) * (1 / 2) +
      ((Real.log (2 * N) : ℂ) + Complex.log I) * (1 / 2) =
      (Real.log (Real.sqrt Real.pi * m) : ℂ) + Complex.log I := by linear_combination hlog' / 2
  rw [e3, exp_add, exp_log I_ne_zero, ← ofReal_exp, Real.exp_log (by positivity)]
  push_cast; ring

lemma sqhalf (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  have := cpow_ofNat_inv_pow x 2
  rwa [show ((OfNat.ofNat 2 : ℂ))⁻¹ = 1 / 2 by norm_num] at this

/-- residues of the Borel transform: the Stokes constants -/
lemma stk (ν N k : ℕ) (hN : 1 ≤ N) (hν : ν ≤ 1) (hk : k + ν ≤ N) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun ξ : ℂ => (ξ - Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)) *
            (ξ ^ (((3 / 2 - ν : ℝ) : ℂ) - 1) * Bf ν N k ξ))
          (𝓝[≠] (Real.pi * Complex.I * (m : ℂ) ^ 2 / (2 * N)))
          (𝓝 (-stokes ν N k m / (2 * Real.pi * Complex.I))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hI := I_ne_zero
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hπ).ne'
  have hsp2 : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    rw [← ofReal_pow, Real.sq_sqrt hπ.le]
  have hRT := IRT N m hN hm
  have hT2 := sqhalf (2 * I * N)
  have hR2 := sqhalf (Real.pi * I * (m : ℂ) ^ 2 / (2 * N))
  have hT0 : (2 * I * N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; rw [h] at hT2; simp [hNc] at hT2
  set ρ : ℂ := Real.pi * I * (m : ℂ) ^ 2 / (2 * N) with hρ
  have hρ0 : ρ ≠ 0 := by
    rw [hρ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hπc hI) (pow_ne_zero _ hmc))
      (mul_ne_zero two_ne_zero hNc)
  have hR0 : ρ ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; rw [h] at hR2; exact hρ0 (by rw [← hR2]; simp)
  set ζ : ℂ := Real.pi * m / N * I with hζ
  have hζ0 : ζ ≠ 0 := by
    rw [hζ]; exact mul_ne_zero (div_ne_zero (mul_ne_zero hπc hmc) hNc) hI
  set c : ℂ := 2 * Real.pi * I / N with hc
  -- a local square root
  set s : ℂ → ℂ := fun ξ => I * (-(c * ξ)) ^ (2 : ℂ)⁻¹ with hs
  have hs2 : ∀ ξ, s ξ ^ 2 = c * ξ := by
    intro ξ; simp only [hs]; rw [mul_pow, cpow_ofNat_inv_pow, I_sq]; ring
  have hcρ : -(c * ρ) = (((Real.pi * m / N) ^ 2 : ℝ) : ℂ) := by
    rw [hc, hρ]; push_cast; field_simp; simp
  have hsρ : s ρ = ζ := by
    simp only [hs]
    rw [hcρ]
    have : ((2 : ℂ)⁻¹) = (((2 : ℕ) : ℂ))⁻¹ := by norm_num
    rw [ofReal_pow, this, ← ofReal_natCast, ]
    rw [show (((Real.pi * m / N : ℝ) : ℂ) ^ 2) ^ ((((2 : ℕ) : ℝ) : ℂ))⁻¹ =
      ((Real.pi * m / N : ℝ) : ℂ) by
        rw [ofReal_natCast]
        exact Complex.pow_cpow_nat_inv two_ne_zero
          (by rw [arg_ofReal_of_nonneg (by positivity)]; have := hπ; norm_num; linarith)
          (by rw [arg_ofReal_of_nonneg (by positivity)]; positivity)]
    rw [hζ]; push_cast; ring
  have hsd : DifferentiableAt ℂ s ρ := by
    have h1 : -(c * ρ) ∈ slitPlane := by
      rw [hcρ]; exact Or.inl (by rw [ofReal_re]; positivity)
    have h2 : DifferentiableAt ℂ (fun ξ : ℂ => -(c * ξ)) ρ := by fun_prop
    exact (h2.cpow_const h1).const_mul I
  have hs' : HasDerivAt s (c / (2 * ζ)) ρ := by
    have h1 := hsd.hasDerivAt
    have h2 := h1.fun_pow 2
    have h3 : HasDerivAt (fun ξ => s ξ ^ 2) c ρ := by
      simp_rw [hs2]
      exact (hasDerivAt_id' ρ).const_mul c |>.congr_deriv (mul_one c)
    have h4 := h2.unique h3
    rw [hsρ] at h4
    refine h1.congr_deriv ?_
    rw [eq_div_iff (by simp [hζ0])]
    rw [← h4]; push_cast; ring
  have hcm : Complex.cos (m * Real.pi) = (-1) ^ m := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (Real.cos_nat_mul_pi m)
    simpa using h
  have hsinh : Complex.sinh (N * ζ) = 0 := by
    have : N * ζ = (m * Real.pi) * I := by rw [hζ]; field_simp
    rw [this, Complex.sinh_mul_I, Complex.sin_nat_mul_pi, zero_mul]
  have hcosh : Complex.cosh (N * ζ) = (-1) ^ m := by
    have : N * ζ = (m * Real.pi) * I := by rw [hζ]; field_simp
    rw [this, Complex.cosh_mul_I]
    exact hcm
  have h1m : ((-1 : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1m2 : (((-1 : ℂ)) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  -- the denominator
  set D : ℂ → ℂ := fun ξ => N * Sh (N * s ξ) with hD
  have hDe : D =ᶠ[𝓝 ρ] fun ξ => Complex.sinh (N * s ξ) / s ξ := by
    have : ∀ᶠ ξ in 𝓝 ρ, s ξ ≠ 0 := hsd.continuousAt.eventually_ne (by rw [hsρ]; exact hζ0)
    filter_upwards [this] with ξ h
    simp only [hD]
    rw [Sh_ne (mul_ne_zero hNc h)]; field_simp
  have hDρ : D ρ = 0 := by
    rw [hDe.eq_of_nhds, hsρ, hsinh, zero_div]
  have hDd : HasDerivAt D ((-1) ^ m * (Real.pi * I) / ζ ^ 2) ρ := by
    have h1 : HasDerivAt (fun ξ => Complex.sinh (N * s ξ))
        (Complex.cosh (N * s ρ) * (N * (c / (2 * ζ)))) ρ :=
      (Complex.hasDerivAt_sinh _).comp ρ (hs'.const_mul (N : ℂ))
    have h2 := h1.fun_div hs' (by rw [hsρ]; exact hζ0)
    refine (h2.congr_of_eventuallyEq hDe).congr_deriv ?_
    rw [hsρ, hsinh, hcosh, hc]
    field_simp
    ring
  have hdne : (-1) ^ m * (Real.pi * I) / ζ ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero h1m (mul_ne_zero hπc hI)) (pow_ne_zero _ hζ0)
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hDd).inv₀ hdne
  have hρs : ρ ∈ slitPlane := by
    refine Or.inr ?_
    have : ρ = ((Real.pi * m ^ 2 / (2 * N) : ℝ) : ℂ) * I := by rw [hρ]; push_cast; field_simp
    rw [this, im_ofReal_mul, I_im, mul_one]
    exact ne_of_gt (by positivity)
  have hcp : Tendsto (fun ξ : ℂ => ξ ^ (((3 / 2 - ν : ℝ) : ℂ) - 1)) (𝓝[≠] ρ)
      (𝓝 (ρ ^ (((3 / 2 - ν : ℝ) : ℂ) - 1))) :=
    ((differentiableAt_id.cpow_const hρs).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hNu : Tendsto (fun ξ : ℂ => Nu ν N k (s ξ)) (𝓝[≠] ρ) (𝓝 (Nu ν N k ζ)) := by
    have : ContinuousAt (fun ξ => Nu ν N k (s ξ)) ρ :=
      ContinuousAt.comp (g := Nu ν N k) (Nu_diff ν N k).continuous.continuousAt hsd.continuousAt
    have h2 := this.tendsto
    rw [hsρ] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hlim := (hcp.mul hNu).mul hsl
  have hval : ρ ^ (((3 / 2 - ν : ℝ) : ℂ) - 1) * Nu ν N k ζ * ((-1) ^ m * (Real.pi * I) / ζ ^ 2)⁻¹ =
      -stokes ν N k m / (2 * Real.pi * I) := by
    have harg : ((N : ℂ) - k) * ζ = (m * Real.pi - Real.pi * k * m / N) * I := by
      rw [hζ]; field_simp
    have hsm : Complex.sin (m * Real.pi) = 0 := Complex.sin_nat_mul_pi m
    interval_cases ν
    · have e0 : (((3 / 2 - ((0 : ℕ) : ℝ) : ℝ) : ℂ) - 1) = 1 / 2 := by push_cast; ring
      rw [e0, Nu, if_pos rfl, P2_ne _ _ hζ0, P, Sh_ne (mul_ne_zero hNc hζ0), hsinh, zero_div,
        zero_sub, harg, Complex.cosh_mul_I, Complex.cos_sub, hsm, hcm, stokes, if_pos rfl]
      generalize Complex.cos (Real.pi * k * m / N) = C0
      have hR : ρ ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) * m * I / (2 * I * N : ℂ) ^ (1 / 2 : ℂ) := by
        rw [eq_div_iff hT0, hRT]
      rw [hR]
      generalize (2 * I * N : ℂ) ^ (1 / 2 : ℂ) = T at *
      field_simp
      ring
    · have e0 : (((3 / 2 - ((1 : ℕ) : ℝ) : ℝ) : ℂ) - 1) = -(1 / 2) := by push_cast; ring
      have hNk : (N : ℂ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (by omega : N ≠ k)
      rw [e0, cpow_neg, Nu, if_neg one_ne_zero, Sh_ne (mul_ne_zero hNk hζ0), harg,
        Complex.sinh_mul_I, Complex.sin_sub, hsm, hcm, stokes, if_neg one_ne_zero, ← harg]
      generalize Complex.sin (Real.pi * k * m / N) = C0
      have hR : ρ ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) * m * I / (2 * I * N : ℂ) ^ (1 / 2 : ℂ) := by
        rw [eq_div_iff hT0, hRT]
      rw [hR, hζ]
      generalize (2 * I * N : ℂ) ^ (1 / 2 : ℂ) = T at *
      have hT2' : T ^ 2 = 2 * I * N := hT2
      field_simp
      ring_nf
      rw [hT2', hsp2]
      linear_combination (-4 * N * Real.pi * C0 * (-1) ^ m) * I_sq
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : ξ - ρ ≠ 0 := sub_ne_zero.2 hξ
  rw [Bf_eq ν N k ξ (s ξ) (hs2 ξ), G]
  change _ = (ξ - ρ) * (_ * (Nu ν N k (s ξ) / D ξ))
  rw [slope_def_field, hDρ, sub_zero, inv_div]
  ring


end MR

open MR in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902_c2.main := by
  intro ν N k hν hN hνk hk
  obtain ⟨p, hp⟩ := Bf_an ν N k hN
  refine ⟨_, Bf ν N k, asym ν N k hN hν hνk hk p hp, ⟨?_, ?_⟩, stk ν N k hN hν hk, ?_⟩
  · intro ξ hξ
    by_cases h0 : ξ = 0
    · rw [h0]; exact (Bf_an ν N k hN).differentiableAt.differentiableWithinAt
    · exact (Bf_diff_ne ν N k hN ξ h0 hξ).differentiableWithinAt
  · have hGG : ∀ l : ℕ, Complex.Gamma (l + (((3 / 2 - ν : ℝ)) : ℂ)) ≠ 0 := by
      intro l
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h1 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h2 : (ν : ℝ) ≤ 1 := by exact_mod_cast hν
      rw [add_re, natCast_re, ofReal_re]; linarith
    have h := hasFPowerSeriesAt_iff.1 hp
    filter_upwards [h] with ξ hξ
    rw [zero_add] at hξ
    have e : (fun l : ℕ => Complex.Gamma (l + (((3 / 2 - ν : ℝ)) : ℂ)) * p.coeff l /
        Complex.Gamma (l + (((3 / 2 - ν : ℝ)) : ℂ)) * ξ ^ l) = fun l => ξ ^ l • p.coeff l := by
      funext l
      rw [smul_eq_mul, mul_div_cancel_left₀, mul_comm]
      exact hGG l
    rw [e]; exact hξ
  · intro τ hτ ε h0 h1 hr1 hr2
    exact med ν N k hN hν hνk hk τ hτ ε h0 h1 hr1 hr2
