import OMAStatements.S_mo_410494_c2
import Mathlib

namespace Y3_410494
open Real OMA.S_mo_410494_c2

noncomputable def g (u : ℝ) : ℝ := sinh u / cosh u + u / cosh u ^ 2

lemma g_cont : Continuous g := by
  unfold g
  exact (continuous_sinh.div continuous_cosh fun u => (cosh_pos u).ne').add
    (continuous_id.div (continuous_cosh.pow 2) fun u => (pow_pos (cosh_pos u) 2).ne')

lemma param {d c x : ℝ} (h : Tangent d c x) :
    0 < x / c ∧ c = 1 / cosh (x / c) ^ 2 ∧ d / 2 - x = sinh (x / c) / cosh (x / c) ∧ d / 2 = g (x / c) := by
  obtain ⟨hc, hx, h1, h2⟩ := h
  have hC := cosh_pos (x / c)
  have hu : 0 < x / c := div_pos hx hc
  have hxu : x = c * (x / c) := by field_simp
  generalize x / c = u at *
  have hs : d / 2 - x = sinh u * (c * cosh u) := by rw [h2]; field_simp
  have hq := cosh_sq u
  have h3 : (c * cosh u ^ 2) ^ 2 = 1 := by
    rw [hs] at h1
    nlinarith [h1]
  have h4 : c * cosh u ^ 2 = 1 := by
    have : 0 < c * cosh u ^ 2 := by positivity
    nlinarith
  have h5 : c = 1 / cosh u ^ 2 := by field_simp; linarith
  have h6 : d / 2 - x = sinh u / cosh u := by rw [hs, h5]; field_simp
  refine ⟨hu, h5, h6, ?_⟩
  have h7 : x = u / cosh u ^ 2 := by rw [hxu, h5]; field_simp
  unfold g; rw [← h6, ← h7]; ring

lemma build {d u : ℝ} (hu : 0 < u) (h : d / 2 = g u) :
    Tangent d (1 / cosh u ^ 2) (u / cosh u ^ 2) ∧ d / 2 - u / cosh u ^ 2 = sinh u / cosh u := by
  have hC := cosh_pos u
  have e : u / cosh u ^ 2 / (1 / cosh u ^ 2) = u := by field_simp
  have e2 : d / 2 - u / cosh u ^ 2 = sinh u / cosh u := by rw [h]; unfold g; ring
  refine ⟨⟨by positivity, by positivity, ?_, ?_⟩, e2⟩
  · rw [e, e2]
    have hq := cosh_sq u
    field_simp
    linarith
  · rw [e, e2]; field_simp

lemma int_val (c x : ℝ) (hc : 0 < c) :
    ∫ z in (-x)..x, 2 * π * (c * cosh (z / c)) * √(1 + sinh (z / c) ^ 2)
      = 2 * π * c * (x + c * (sinh (x / c) * cosh (x / c))) := by
  have hd : ∀ z ∈ Set.uIcc (-x) x, HasDerivAt (fun z => π * c * (z + c * (sinh (z / c) * cosh (z / c))))
      (2 * π * (c * cosh (z / c)) * √(1 + sinh (z / c) ^ 2)) z := by
    intro z _
    have h0 : HasDerivAt (fun z : ℝ => z / c) (1 / c) z := (hasDerivAt_id z).div_const c
    have h1 := ((hasDerivAt_id z).add (((h0.sinh).mul (h0.cosh)).const_mul c)).const_mul (π * c)
    refine h1.congr_deriv ?_
    have hq := cosh_sq (z / c)
    have hs : √(1 + sinh (z / c) ^ 2) = cosh (z / c) := by rw [add_comm, ← hq, sqrt_sq (cosh_pos _).le]
    rw [hs]
    field_simp
    linear_combination (-1 : ℝ) * hq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [neg_div, sinh_neg, cosh_neg]
  ring

lemma area_iff {d c x : ℝ} (hd : 0 < d) (h : Tangent d c x) :
    area d c x < 8 * π ↔ d * (1 + (d / 2 - x)) < 4 := by
  obtain ⟨hu, h5, h6, -⟩ := param h
  have hC := cosh_pos (x / c)
  have hq := cosh_sq (x / c)
  unfold area
  rw [int_val c x h.1]
  have e1 : c * (sinh (x / c) * cosh (x / c)) = d / 2 - x := by
    rw [h6]
    generalize x / c = u at *
    rw [h5]; field_simp
  have e2 : c = 1 - (d / 2 - x) ^ 2 := by
    rw [h6]
    generalize x / c = u at *
    rw [h5]; field_simp; linarith
  have e3 : d / 2 - x < 1 := by
    rw [h6, div_lt_one hC]; exact sinh_lt_cosh _
  rw [e1]
  generalize ht : d / 2 - x = t at *
  have e4 : 2 * (2 * π * (1 + t)) + 2 * π * c * (x + t) - 8 * π = π * (1 - t) * (d * (1 + t) - 4) := by
    have : x + t = d / 2 := by rw [← ht]; ring
    rw [this, e2]; ring
  have hp : 0 < π * (1 - t) := mul_pos pi_pos (by linarith)
  constructor
  · intro h'
    by_contra hh
    have := mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hh))
    linarith
  · intro h'
    have := mul_neg_of_pos_of_neg hp (sub_neg.2 h')
    linarith

lemma g_deriv (u : ℝ) : HasDerivAt g (2 * (cosh u - u * sinh u) / cosh u ^ 3) u := by
  have hC := (cosh_pos u).ne'
  have h := ((hasDerivAt_sinh u).div (hasDerivAt_cosh u) hC).add
    ((hasDerivAt_id u).div ((hasDerivAt_cosh u).pow 2) (pow_ne_zero 2 hC))
  refine h.congr_deriv ?_
  have hq := cosh_sq u
  simp only [id, Pi.pow_apply]
  field_simp
  push_cast
  linear_combination (cosh u) ^ 2 * hq

lemma tanh_form (u : ℝ) : sinh u / cosh u = (exp (2 * u) - 1) / (exp (2 * u) + 1) := by
  rw [sinh_eq, cosh_eq, exp_neg, two_mul, exp_add]
  have := exp_pos u
  field_simp

lemma sign_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : u * (sinh u / cosh u) ≤ v * (sinh v / cosh v) := by
  rw [tanh_form, tanh_form]
  have h1 : (1 : ℝ) ≤ exp (2 * u) := one_le_exp (by linarith)
  have h2 : exp (2 * u) ≤ exp (2 * v) := exp_le_exp.2 (by linarith)
  refine mul_le_mul huv ?_ (div_nonneg (by linarith) (by linarith)) (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma g_le {u₀ : ℝ} (h0 : 0 < u₀) (h : u₀ * (sinh u₀ / cosh u₀) = 1) {u : ℝ} (hu : 0 < u) : g u ≤ u₀ := by
  have hg : g u₀ = u₀ := by
    have hC := cosh_pos u₀
    have hq := cosh_sq u₀
    unfold g
    have h' : u₀ * sinh u₀ = cosh u₀ := by field_simp at h; linarith
    field_simp
    linear_combination (-sinh u₀) * h' - u₀ * hq
  rw [← hg]
  rcases le_total u u₀ with hl | hl
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀) g_cont.continuousOn
      (fun x _ => (g_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) ⟨hu.le, hl⟩ ⟨h0.le, le_rfl⟩ hl
    rw [interior_Icc] at hx
    rw [(g_deriv x).deriv]
    have hC := cosh_pos x
    have := sign_mono hx.1.le hx.2.le
    rw [h, ← mul_div_assoc, div_le_one hC] at this
    exact div_nonneg (by linarith) (by positivity)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici u₀) g_cont.continuousOn
      (fun x _ => (g_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) Set.self_mem_Ici hl hl
    rw [interior_Ici] at hx
    rw [(g_deriv x).deriv]
    have hC := cosh_pos x
    have := sign_mono h0.le (le_of_lt hx)
    rw [h, ← mul_div_assoc, one_le_div hC] at this
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma g_self {u₀ : ℝ} (h : u₀ * (sinh u₀ / cosh u₀) = 1) : g u₀ = u₀ := by
  have hC := cosh_pos u₀
  have hq := cosh_sq u₀
  unfold g
  have h' : u₀ * sinh u₀ = cosh u₀ := by field_simp at h; linarith
  field_simp
  linear_combination (-sinh u₀) * h' - u₀ * hq

lemma g_zero : g 0 = 0 := by simp [g]

lemma root : ∃ u₀ : ℝ, 1.19 < u₀ ∧ u₀ < 1.2 ∧ u₀ * (sinh u₀ / cosh u₀) = 1 := by
  have e1 := exp_one_gt_d9
  have e1' := exp_one_lt_d9
  have b1 : (11 : ℝ) < exp (2 * 1.2) := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1 by norm_num)
    have : exp (2 * 1.2 : ℝ) = exp 1 ^ 2 * exp 0.1 ^ 4 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num
    rw [this]
    calc (11 : ℝ) < 2.718 ^ 2 * (1 + 0.1 + 0.1 ^ 2 / 2) ^ 4 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have b2 : exp (2 * 1.19) < (11.5 : ℝ) := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.31 by norm_num)
    have h3 : exp (2 * 1.19 : ℝ) * exp 0.31 ^ 2 = exp 1 ^ 3 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num
    have h4 : exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 := by gcongr; linarith
    have h5 : ((1 : ℝ) + 0.31 + 0.31 ^ 2 / 2) ^ 2 ≤ exp 0.31 ^ 2 := by gcongr
    by_contra hh
    have := mul_le_mul (not_lt.1 hh) h5 (by positivity) (exp_pos _).le
    norm_num at *
    linarith
  have hcont : ContinuousOn (fun u : ℝ => u * (sinh u / cosh u)) (Set.Icc 1.19 1.2) :=
    (continuous_id.mul (continuous_sinh.div continuous_cosh fun u => (cosh_pos u).ne')).continuousOn
  have := intermediate_value_Ioo (by norm_num : (1.19 : ℝ) ≤ 1.2) hcont
  obtain ⟨u, hu, h⟩ := this (show (1 : ℝ) ∈ _ from by
    constructor
    · simp only [tanh_form]
      rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
    · simp only [tanh_form]
      rw [← mul_div_assoc, one_lt_div (by positivity)]; linarith)
  exact ⟨u, hu.1, hu.2, h⟩

lemma exist_iff {u₀ : ℝ} (h0 : 0 < u₀) (h : u₀ * (sinh u₀ / cosh u₀) = 1) (d : ℝ) (hd : 0 < d) :
    (∃ c x, Tangent d c x) ↔ d ≤ 2 * u₀ := by
  constructor
  · rintro ⟨c, x, ht⟩
    obtain ⟨hu, -, -, h7⟩ := param ht
    have := g_le h0 h hu
    linarith
  · intro hle
    obtain ⟨u, hu, hg⟩ := intermediate_value_Icc h0.le g_cont.continuousOn
      (show d / 2 ∈ Set.Icc (g 0) (g u₀) by rw [g_zero, g_self h]; constructor <;> linarith)
    have hpos : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; rw [g_zero] at hg; linarith)
    exact ⟨_, _, (build hpos hg.symm).1⟩

lemma small (d : ℝ) (h2 : 2 ≤ d) (h3 : d ≤ 2.3) : ∃ c x, Tangent d c x ∧ area d c x < 8 * π := by
  have e1 := exp_one_gt_d9
  have e1' := exp_one_lt_d9
  have b1 : (6.1 : ℝ) < exp (2 * 0.92) := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.42 by norm_num)
    have : exp (2 * 0.92 : ℝ) = exp 1 * exp 0.42 ^ 2 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    rw [this]
    calc (6.1 : ℝ) < 2.718 * (1 + 0.42 + 0.42 ^ 2 / 2) ^ 2 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have b2 : exp (2 * 0.92) < (6.4 : ℝ) := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.16 by norm_num)
    have h3 : exp (2 * 0.92 : ℝ) * exp 0.16 = exp 1 ^ 2 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have h4 : exp 1 ^ 2 < (2.7183 : ℝ) ^ 2 := by gcongr; linarith
    by_contra hh
    have := mul_le_mul (not_lt.1 hh) h (by positivity) (exp_pos _).le
    norm_num at *
    linarith
  have gE : g 0.92 = ((exp (2 * 0.92) ^ 2 - 1) + 3.68 * exp (2 * 0.92)) / (exp (2 * 0.92) + 1) ^ 2 := by
    have hq := cosh_sq 0.92
    have hC := cosh_pos 0.92
    have : g 0.92 = sinh 0.92 / cosh 0.92 + 0.92 * (1 - (sinh 0.92 / cosh 0.92) ^ 2) := by
      unfold g; field_simp; linarith
    rw [this, tanh_form]
    have := exp_pos (2 * 0.92)
    field_simp; ring
  have g1 : 1.15 < g 0.92 := by
    rw [gE, lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨u, hu, hg⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 0.92) g_cont.continuousOn
      (show d / 2 ∈ Set.Icc (g 0) (g 0.92) by rw [g_zero]; constructor <;> linarith)
  have hpos : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; rw [g_zero] at hg; linarith)
  obtain ⟨ht, e⟩ := build hpos hg.symm
  refine ⟨_, _, ht, (area_iff (by linarith) ht).2 ?_⟩
  rw [e, tanh_form]
  have h6 : exp (2 * u) ≤ exp (2 * 0.92) := exp_le_exp.2 (by linarith [hu.2])
  have hE := exp_pos (2 * u)
  have h7 : (exp (2 * u) - 1) / (exp (2 * u) + 1) < 0.73 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h8 : 0 ≤ 1 + (exp (2 * u) - 1) / (exp (2 * u) + 1) := by
    have : 1 + (exp (2 * u) - 1) / (exp (2 * u) + 1) = 2 * exp (2 * u) / (exp (2 * u) + 1) := by field_simp; ring
    rw [this]; positivity
  nlinarith

lemma all : type_of% @OMA.S_mo_410494_c2.main := by
  refine ⟨?_, fun d c x hd h => area_iff hd h, small⟩
  obtain ⟨u, h1, h2, h3⟩ := root
  exact ⟨u, h1, h2, by rw [tanh_eq_sinh_div_cosh]; exact h3, exist_iff (by linarith) h3⟩

end Y3_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494_c2.main := Y3_410494.all
