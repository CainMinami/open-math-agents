import OMAStatements.S_arxiv_2203_10025_c2
import Mathlib

namespace GS22

lemma const_of (f f' : ℝ → ℝ) (hf : Continuous f) (h : ∀ t > 0, HasDerivAt f (f' t) t)
    (h0 : ∀ t > 0, f' t = 0) (t : ℝ) (ht : 0 ≤ t) : f t = f 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' ht hf.continuousOn (fun x hx => h x hx.1)
    rw [h0 c hc.1, eq_comm, div_eq_zero_iff] at he
    rcases he with he | he <;> linarith

lemma lowN (s : ℝ) (hs : 0 ≤ s) : s ≤ (1 - Real.exp (-s)) * (1 + s) := by
  have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-s)).le]

lemma upN (s : ℝ) (hs : 0 ≤ s) : (1 - Real.exp (-s)) * (1 + s) ≤ 2 * s := by
  have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h2 := Real.exp_pos (-s)
  rcases le_total s 1 with h | h
  · nlinarith
  · nlinarith

lemma solve (l : ℝ) (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (h1 : ∀ t > 0, HasDerivAt u (v t) t) (h2 : ∀ t > 0, HasDerivAt v (l ^ 2 * u t) t)
    (u0 : u 0 = 0) (v0 : v 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    v t - l * u t = Real.exp (-(l * t)) := by
  have hE : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (l * t)) (Real.exp (l * t) * l) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul l).exp
  have := const_of (fun t => Real.exp (l * t) * (v t - l * u t)) _ (by fun_prop)
    (fun t ht => (hE t).mul ((h2 t ht).sub ((h1 t ht).const_mul l))) (fun t _ => by ring) t ht
  simp only [u0, v0, mul_zero, Real.exp_zero, sub_zero, mul_one] at this
  rw [Real.exp_neg]
  field_simp
  linarith

end GS22

open GS22 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025_c2.main := by
  intro l φ hl ⟨hφ, h0, hode⟩
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.iterate_deriv' 1 1
  have hd' : Differentiable ℝ (deriv φ) := hφ'.differentiable (by norm_num)
  have hc' : Continuous (deriv φ) := hφ'.continuous
  have hc : Continuous φ := hφ.continuous
  set u : ℝ → ℝ := fun t => φ t * Real.sinh t with hu
  set v : ℝ → ℝ := fun t => deriv φ t * Real.sinh t + φ t * Real.cosh t with hv
  have huc : Continuous u := by fun_prop
  have hvc : Continuous v := by fun_prop
  have h1 : ∀ t > 0, HasDerivAt u (v t) t := fun t _ =>
    (hd t).hasDerivAt.mul (Real.hasDerivAt_sinh t)
  have h2 : ∀ t > 0, HasDerivAt v (l ^ 2 * u t) t := fun t ht => by
    have := ((hd' t).hasDerivAt.mul (Real.hasDerivAt_sinh t)).add
      ((hd t).hasDerivAt.mul (Real.hasDerivAt_cosh t))
    have hs : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.2 ht).ne'
    have h3 := hode t ht
    have h4 : (deriv (deriv φ) t + 2 * (Real.cosh t / Real.sinh t) * deriv φ t) * Real.sinh t
        = (l ^ 2 - 1) * φ t * Real.sinh t := by rw [h3]
    have h5 : (deriv (deriv φ) t + 2 * (Real.cosh t / Real.sinh t) * deriv φ t) * Real.sinh t
        = deriv (deriv φ) t * Real.sinh t + 2 * Real.cosh t * deriv φ t := by field_simp
    have h6 : l ^ 2 * u t = deriv (deriv φ) t * Real.sinh t + deriv φ t * Real.cosh t
        + (deriv φ t * Real.cosh t + φ t * Real.sinh t) := by
      show l ^ 2 * (φ t * Real.sinh t) = _
      linear_combination h5 - h4
    rw [h6]
    exact this
  have u0 : u 0 = 0 := by simp [hu]
  have v0 : v 0 = 1 := by simp [hv, h0]
  have key := solve l u v huc hvc h1 h2 u0 v0
  have key' := solve (-l) u v huc hvc h1 (by simpa using h2) u0 v0
  have cf : ∀ t ≥ 0, (0 < l → u t = Real.sinh (l * t) / l) ∧ (l = 0 → u t = t) := by
    intro t ht
    constructor
    · intro hl'
      have a := key t ht
      have b := key' t ht
      rw [Real.sinh_eq]
      field_simp
      simp only [neg_mul, neg_neg] at b
      linarith
    · intro hl0
      subst hl0
      have := const_of (fun t => u t - t) (fun t => v t - 1) (by fun_prop)
        (fun t ht => (h1 t ht).sub (hasDerivAt_id t))
        (fun t ht => by have := key t ht.le; simp at this; linarith) t ht
      simp only [u0] at this
      linarith
  refine ⟨cf, fun t ht => ?_⟩
  unfold OMA.S_arxiv_2203_10025_c2.bound
  rcases ht.eq_or_lt with h | ht
  · subst h; simp [h0]; norm_num
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hS : Real.exp t * (1 - Real.exp (-(2 * t))) = 2 * Real.sinh t := by
    rw [mul_sub, ← Real.exp_add, Real.sinh_eq]; ring_nf
  have n1 := lowN (2 * t) (by linarith)
  have n2 := upN (2 * t) (by linarith)
  set N := 1 - Real.exp (-(2 * t)) with hN
  have hNpos : 0 < N := by
    have := Real.exp_pos t
    by_contra hh
    nlinarith
  have hlt : 0 ≤ l * t := by positivity
  have hE2 : Real.exp ((l - 1) * t) * Real.exp t = Real.exp (l * t) := by
    rw [← Real.exp_add]; ring_nf
  have hA : 0 < Real.exp (l * t) := Real.exp_pos _
  -- φ t * N = exp((l-1)t) * M with M between
  obtain ⟨M, hM, m1, m2⟩ : ∃ M, φ t * N = Real.exp ((l - 1) * t) * M ∧
      2 * t ≤ M * (1 + 2 * (l * t)) ∧ M * (1 + 2 * (l * t)) ≤ 2 * (2 * t) := by
    rcases hl.eq_or_lt with h | hl'
    · refine ⟨2 * t, ?_, ?_, ?_⟩
      · have := (cf t ht.le).2 h.symm
        simp only [hu] at this
        have hh : Real.exp t * (φ t * N) = Real.exp t * (Real.exp ((l - 1) * t) * (2 * t)) := by
          have h7 : Real.exp t * Real.exp ((l - 1) * t) = 1 := by rw [← Real.exp_add, ← h]; simp
          linear_combination φ t * hS + 2 * this - 2 * t * h7
        exact mul_left_cancel₀ (Real.exp_pos t).ne' hh
      · simp [← h]
      · simp [← h]; linarith
    · have a1 := lowN (2 * (l * t)) (by linarith)
      have a2 := upN (2 * (l * t)) (by linarith)
      have hS' : Real.exp (l * t) * (1 - Real.exp (-(2 * (l * t)))) = 2 * Real.sinh (l * t) := by
        rw [mul_sub, ← Real.exp_add, Real.sinh_eq]; ring_nf
      refine ⟨(1 - Real.exp (-(2 * (l * t)))) / l, ?_, ?_, ?_⟩
      · have := (cf t ht.le).1 hl'
        simp only [hu] at this
        have hh : Real.exp t * (φ t * N) =
            Real.exp t * (Real.exp ((l - 1) * t) * ((1 - Real.exp (-(2 * (l * t)))) / l)) := by
          have e : Real.exp t * (Real.exp ((l - 1) * t) * ((1 - Real.exp (-(2 * (l * t)))) / l))
            = (Real.exp (l * t) * (1 - Real.exp (-(2 * (l * t))))) / l := by
            rw [← hE2]; ring
          rw [e, hS']
          linear_combination φ t * hS + 2 * this
        exact mul_left_cancel₀ (Real.exp_pos t).ne' hh
      · rw [div_mul_eq_mul_div, le_div_iff₀ hl']; linarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ hl']; linarith
  have hX : 0 < Real.exp ((l - 1) * t) := Real.exp_pos _
  have hφ : φ t = Real.exp ((l - 1) * t) * (M / N) := by
    field_simp; linarith
  have hMpos : 0 < M := by
    by_contra hh
    nlinarith
  rw [hφ]
  constructor
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hX.le
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hNpos]
    nlinarith [mul_nonneg hMpos.le hlt]
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hX.le
    rw [← mul_div_assoc, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith [mul_nonneg hMpos.le hlt, mul_le_mul_of_nonneg_left n1 hMpos.le]
