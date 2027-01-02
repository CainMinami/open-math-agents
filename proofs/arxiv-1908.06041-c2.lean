import OMAStatements.S_arxiv_1908_06041_c2
import Mathlib

namespace W04

open OMA.S_arxiv_1908_06041_c2

lemma du (k : ℂ) (x : ℝ) : HasDerivAt (u k) (k * Complex.sinh (k * x)) x := by
  have h : HasDerivAt (fun w : ℂ => Complex.cosh (k * w)) (Complex.sinh (k * x) * k) (x : ℂ) := by
    have := (Complex.hasDerivAt_cosh (k * x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul k)
    simpa [Function.comp_def] using this
  have := h.comp_ofReal
  rw [mul_comm]; exact this

lemma ddu (k : ℂ) (x : ℝ) : deriv (deriv (u k)) x = k ^ 2 * u k x := by
  have e : deriv (u k) = fun y : ℝ => k * Complex.sinh (k * y) := by
    funext y; exact (du k y).deriv
  rw [e]
  have h : HasDerivAt (fun w : ℂ => k * Complex.sinh (k * w)) (k * (Complex.cosh (k * x) * k)) (x : ℂ) := by
    have := (Complex.hasDerivAt_sinh (k * x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul k)
    exact (by simpa [Function.comp_def] using this : HasDerivAt (fun w : ℂ => Complex.sinh (k * w)) _ _).const_mul k
  rw [h.comp_ofReal.deriv]
  unfold u; ring

lemma tanh_half (y : ℝ) (hy : 1 ≤ y) : 1 / 2 ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos y), Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 3 ≤ Real.exp y * Real.exp y := by
    rw [← Real.exp_add]; have := Real.add_one_le_exp (y + y); linarith
  have hp : 0 < Real.exp (-y) := Real.exp_pos _
  nlinarith

end W04

open OMA.S_arxiv_1908_06041_c2 W04 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041_c2.main := by
  intro a ha
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have ht : Complex.tanh (k * a) = Complex.sinh (k * a) / Complex.cosh (k * a) := Complex.tanh_eq_sinh_div_cosh _
    refine ⟨fun x => by rw [ddu]; ring, ?_, ?_, ?_⟩
    · rw [(du k a).deriv, ht]; unfold u; field_simp; ring
    · rw [(du k (-a)).deriv, ht]; unfold u
      push_cast
      rw [show k * -(a : ℂ) = -(k * a) by ring, Complex.sinh_neg, Complex.cosh_neg]
      field_simp; ring
    · rw [ht]
      have hc := Complex.cosh_sq_sub_sinh_sq (k * a)
      field_simp
      linear_combination (-k ^ 2) * hc
  · refine Filter.tendsto_atBot_mono' _ (f₁ := fun k : ℝ => -k / 2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 / a)] with k hk
      have hka : 1 ≤ k * a := by rw [div_le_iff₀ ha] at hk; linarith
      have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
      have := W04.tanh_half (k * a) hka
      nlinarith
    · have : Filter.Tendsto (fun k : ℝ => k / 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_div_const (by norm_num)
      have := Filter.tendsto_neg_atTop_atBot.comp this
      refine this.congr fun k => ?_
      simp; ring
  · have hlim : Filter.Tendsto (fun k : ℝ => 4 / (4 * a ^ 2) * ((2 * a * k) ^ 2 * Real.exp (-(2 * a * k))))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Filter.tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * a by positivity))
      have := h1.const_mul (4 / (4 * a ^ 2))
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with k
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 0] with k hk
      have hc : Real.exp (k * a) / 2 ≤ Real.cosh (k * a) := by
        rw [Real.cosh_eq]; have := Real.exp_pos (-(k * a)); linarith
      have hep : 0 < Real.exp (k * a) := Real.exp_pos _
      have hcp : 0 < Real.cosh (k * a) := Real.cosh_pos _
      have he2 : Real.exp (-(2 * a * k)) * Real.exp (k * a) ^ 2 = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
      have hsq : Real.exp (k * a) ^ 2 / 4 ≤ Real.cosh (k * a) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have ha2 : a ^ 2 ≠ 0 := by positivity
      have : 4 / (4 * a ^ 2) * ((2 * a * k) ^ 2 * Real.exp (-(2 * a * k))) =
          4 * k ^ 2 * Real.exp (-(2 * a * k)) := by field_simp; ring
      rw [this]
      have hE : 0 ≤ Real.exp (-(2 * a * k)) := (Real.exp_pos _).le
      have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hk2) hE)]
