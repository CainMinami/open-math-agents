import OMAStatements.S_mo_242403_c2
import Mathlib

/-!
Expand `1 / (e^x - c x) = ∑ c^n x^n e^(-(n+1)x)`, where `x e^(-x) ≤ 1/e` gives geometric convergence, and integrate each
term as a Gamma integral. The second part is the chain rule in both directions.
-/

namespace Integrals242403

open MeasureTheory Set

/-- The `n`-th term of the expansion. -/
noncomputable def term (c : ℝ) (n : ℕ) (x : ℝ) : ℝ := (c * (x * Real.exp (-x))) ^ n * Real.exp (-x)

lemma xexp_le {x : ℝ} (hx : 0 ≤ x) : |x * Real.exp (-x)| ≤ (Real.exp 1)⁻¹ := by
  rw [abs_of_nonneg (by positivity), ← Real.exp_neg]
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) := by gcongr
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

lemma ratio_le (c : ℝ) {x : ℝ} (hx : 0 ≤ x) : |c * (x * Real.exp (-x))| ≤ |c| / Real.exp 1 := by
  rw [abs_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (xexp_le hx) (abs_nonneg _)

lemma gamma_int (n : ℕ) : ∫ x in Ioi (0 : ℝ), (x * Real.exp (-x)) ^ n * Real.exp (-x) =
    (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (n : ℝ) + 1)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  have h2 : ((1 : ℝ) / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) * (n.factorial : ℝ) =
      (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1) := by
    have h3 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [h3, Real.rpow_natCast, one_div, inv_pow]
    field_simp
  rw [← h2, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma gamma_integrable (n : ℕ) :
    Integrable (fun x : ℝ => (x * Real.exp (-x)) ^ n * Real.exp (-x)) (volume.restrict (Ioi 0)) := by
  by_contra h
  have h1 := integral_undef h
  rw [gamma_int] at h1
  have : (0 : ℝ) < (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1) := by positivity
  linarith

lemma term_eq (c : ℝ) (n : ℕ) (x : ℝ) :
    term c n x = c ^ n * ((x * Real.exp (-x)) ^ n * Real.exp (-x)) := by
  unfold term; rw [mul_pow]; ring

lemma term_integral (c : ℝ) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), term c n x = c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1) := by
  simp only [term_eq]
  rw [integral_const_mul, gamma_int, mul_div_assoc]

lemma term_integrable (c : ℝ) (n : ℕ) : Integrable (term c n) (volume.restrict (Ioi 0)) := by
  have h := (gamma_integrable n).const_mul (c ^ n)
  exact h.congr (Filter.Eventually.of_forall fun x => (term_eq c n x).symm)

lemma exp_integrable : Integrable (fun x : ℝ => Real.exp (-x)) (volume.restrict (Ioi 0)) := by
  simpa using gamma_integrable 0

lemma exp_integral : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
  simpa using gamma_int 0

lemma term_norm_le (c : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖term c n x‖ ≤ (|c| / Real.exp 1) ^ n * Real.exp (-x) := by
  unfold term
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos (-x))]
  gcongr
  exact ratio_le c hx

lemma term_norm_integral (c : ℝ) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), ‖term c n x‖ ≤ (|c| / Real.exp 1) ^ n := by
  calc ∫ x in Ioi (0 : ℝ), ‖term c n x‖ ≤ ∫ x in Ioi (0 : ℝ), (|c| / Real.exp 1) ^ n * Real.exp (-x) :=
        setIntegral_mono_on (term_integrable c n).norm (exp_integrable.const_mul _) measurableSet_Ioi
          fun x hx => term_norm_le c n (le_of_lt hx)
    _ = (|c| / Real.exp 1) ^ n := by rw [integral_const_mul, exp_integral, mul_one]

lemma rewrite_fn (c x : ℝ) : 1 / (Real.exp x - c * x) =
    (1 - c * (x * Real.exp (-x)))⁻¹ * Real.exp (-x) := by
  have h : Real.exp x - c * x = Real.exp x * (1 - c * (x * Real.exp (-x))) := by
    have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (c * x) * h1
  rw [h, one_div, mul_inv, Real.exp_neg, mul_comm]

lemma series_part (c : ℝ) (hc : |c| < Real.exp 1) :
    IntegrableOn (fun x : ℝ => 1 / (Real.exp x - c * x)) (Ioi 0) ∧
      HasSum (fun n : ℕ => c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1))
        (∫ x in Ioi (0 : ℝ), 1 / (Real.exp x - c * x)) ∧
      ∀ N : ℕ, |(∫ x in Ioi (0 : ℝ), 1 / (Real.exp x - c * x)) -
          ∑ n ∈ Finset.range N, c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1)| ≤
        (|c| / Real.exp 1) ^ N / (1 - |c| / Real.exp 1) := by
  have hq0 : 0 ≤ |c| / Real.exp 1 := by positivity
  have hq1 : |c| / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr hc
  have hpt : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n => term c n x) (1 / (Real.exp x - c * x)) := by
    intro x hx
    rw [rewrite_fn]
    exact (hasSum_geometric_of_abs_lt_one ((ratio_le c (le_of_lt hx)).trans_lt hq1)).mul_right _
  have hsum : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖term c n x‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (term_norm_integral c)
      (summable_geometric_of_lt_one hq0 hq1)
  have hS := hasSum_integral_of_summable_integral_norm (term_integrable c) hsum
  have hI : ∫ x in Ioi (0 : ℝ), ∑' n, term c n x = ∫ x in Ioi (0 : ℝ), 1 / (Real.exp x - c * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => (hpt x hx).tsum_eq
  rw [hI] at hS
  simp only [term_integral] at hS
  refine ⟨?_, hS, fun N => ?_⟩
  · refine Integrable.mono' (exp_integrable.const_mul (1 - |c| / Real.exp 1)⁻¹) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have h1 := (le_abs_self _).trans (ratio_le c (le_of_lt hx))
      rw [rewrite_fn, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x)),
        abs_of_pos (inv_pos.mpr (by linarith))]
      have h2 : 0 < 1 - |c| / Real.exp 1 := by linarith
      gcongr
  · have hb : ∀ n : ℕ, ‖c ^ n * (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (n + 1)‖ ≤ 1 * (|c| / Real.exp 1) ^ n := by
      intro n
      rw [← term_integral, one_mul]
      exact (norm_integral_le_integral_norm _).trans (term_norm_integral c n)
    have h := norm_sub_le_of_geometric_bound_of_hasSum hq1 hb hS N
    rw [norm_sub_rev, Real.norm_eq_abs, one_mul] at h
    exact h

lemma substitution_part (F : ℝ → ℝ) (t : ℝ) (ht : t * Real.exp t ≠ 1) :
    HasDerivAt F (1 / (Real.exp (-t) + Real.log (Real.exp (-t)))) (Real.exp (-t)) ↔
      HasDerivAt (fun s => F (Real.exp (-s))) (1 / (t * Real.exp t - 1)) t := by
  have hE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-t)
  have hne : t * Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hne2 : Real.exp (-t) + -t ≠ 0 := by
    intro h
    apply hne
    have : Real.exp t * (Real.exp (-t) + -t) = 0 := by rw [h, mul_zero]
    linear_combination hE - this
  have hg : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  rw [Real.log_exp]
  constructor
  · intro h
    refine (h.comp t hg).congr_deriv ?_
    rw [div_mul_eq_mul_div, div_eq_div_iff hne2 hne]
    linear_combination (-t) * hE
  · intro h
    have hl : HasDerivAt (fun x => -Real.log x) (-(Real.exp (-t))⁻¹) (Real.exp (-t)) :=
      (Real.hasDerivAt_log hpos.ne').neg
    have ht' : -Real.log (Real.exp (-t)) = t := by rw [Real.log_exp, neg_neg]
    have h2 : HasDerivAt ((fun s => F (Real.exp (-s))) ∘ fun x => -Real.log x)
        (1 / (t * Real.exp t - 1) * -(Real.exp (-t))⁻¹) (Real.exp (-t)) :=
      HasDerivAt.comp _ (by rw [ht']; exact h) hl
    have h3 : F =ᶠ[nhds (Real.exp (-t))] ((fun s => F (Real.exp (-s))) ∘ fun x => -Real.log x) := by
      filter_upwards [lt_mem_nhds hpos] with x hx
      simp [Real.exp_log hx]
    refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
    rw [Real.exp_neg, inv_inv, div_mul_eq_mul_div, div_eq_div_iff hne (by rw [← Real.exp_neg]; exact hne2),
      ← Real.exp_neg]
    linear_combination (-1 : ℝ) * hE

end Integrals242403

open Integrals242403 in
theorem OMA.solution : type_of% @OMA.S_mo_242403_c2.main :=
  ⟨series_part, substitution_part⟩
