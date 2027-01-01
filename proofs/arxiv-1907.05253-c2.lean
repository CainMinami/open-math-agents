import OMAStatements.S_arxiv_1907_05253_c2
import Mathlib

namespace W04

open OMA.S_arxiv_1907_05253_c2

lemma d1 (r : ℝ) (hr : 0 < r) : HasDerivAt sing (-2 / r) r := by
  have := (Real.hasDerivAt_log hr.ne').const_mul (-2)
  unfold sing
  refine this.congr_deriv ?_
  ring

lemma dsing_eq : ∀ r, 0 < r → deriv sing r = -2 / r := fun r hr => (d1 r hr).deriv

lemma d2 (r : ℝ) (hr : 0 < r) : deriv (deriv sing) r = 2 / r ^ 2 := by
  have hev : deriv sing =ᶠ[nhds r] fun s => -2 / s := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact dsing_eq s hs
  rw [hev.deriv_eq]
  have h := (hasDerivAt_inv hr.ne').const_mul (-2)
  have : (fun s : ℝ => -2 / s) = fun s => -2 * s⁻¹ := by funext s; ring
  rw [this, h.deriv]
  field_simp

lemma expsing (r : ℝ) (hr : 0 < r) : Real.exp (sing r) * r ^ 2 = 1 := by
  unfold sing
  have : -2 * Real.log r = - Real.log (r ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end W04

open OMA.S_arxiv_1907_05253_c2 W04 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_05253_c2.main := by
  intro n hn
  refine ⟨fun r hr => ?_, ?_⟩
  · have he := expsing r hr
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have hex : Real.exp (sing r) = 1 / r ^ 2 := by
      field_simp; linarith
    refine ⟨?_, ?_⟩
    · unfold radLap
      rw [d2 r hr, dsing_eq r hr, hex]
      field_simp
      ring
    · rw [mul_assoc, he, mul_one]
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · intro h
      have h1 : (8 : ℝ) * ((n : ℝ) - 2) ≤ ((n : ℝ) - 2) * ((n : ℝ) - 2) := by nlinarith
      have h2 : (8 : ℝ) ≤ (n : ℝ) - 2 := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast (show (10 : ℝ) ≤ n by linarith)
    · intro h
      have h' : (10 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
