import OMAStatements.S_arxiv_2310_00209_c2
import Mathlib

namespace KC2_2310_00209

lemma bounded_of_pos (w : ℝ) (hw : 0 < w) (y v : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-w * y t) t) : ∃ C : ℝ, ∀ t, |y t| ≤ C := by
  have hE : ∀ t, HasDerivAt (fun s => v s * v s + w * (y s * y s)) 0 t := by
    intro t
    exact (((hv t).mul (hv t)).add (((hy t).mul (hy t)).const_mul w)).congr_deriv (by ring)
  have hconst : ∀ t, (fun s => v s * v s + w * (y s * y s)) t =
      (fun s => v s * v s + w * (y s * y s)) 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  set E0 := v 0 * v 0 + w * (y 0 * y 0)
  refine ⟨Real.sqrt (E0 / w), fun t => ?_⟩
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ hw]
  have := hconst t
  simp only at this
  nlinarith [mul_self_nonneg (v t)]

end KC2_2310_00209

open KC2_2310_00209 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209_c2.main := by
  intro a lam hlam
  constructor
  · intro h
    by_contra ha
    push Not at ha
    rcases lt_or_eq_of_le ha with ha | ha
    · -- a < 0: an exponentially growing mode
      set c := Real.sqrt (-(a * lam)) with hc
      have hpos : 0 < -(a * lam) := by nlinarith
      have hc0 : 0 < c := Real.sqrt_pos.mpr hpos
      have hcc : c * c = -(a * lam) := Real.mul_self_sqrt hpos.le
      obtain ⟨C, hC⟩ := h (fun t => Real.exp (c * t)) (fun t => c * Real.exp (c * t))
        (fun t => ((hasDerivAt_id' t).const_mul c).exp.congr_deriv (by ring))
        (fun t => (((hasDerivAt_id' t).const_mul c).exp.const_mul c).congr_deriv (by
          rw [← hcc]; ring))
      have h1 := hC (|C| / c)
      have h2 : c * (|C| / c) = |C| := by field_simp
      rw [h2, abs_of_pos (Real.exp_pos _)] at h1
      have h3 := Real.add_one_le_exp |C|
      have h4 := le_abs_self C
      linarith
    · -- a = 0: a linearly growing mode
      subst ha
      obtain ⟨C, hC⟩ := h (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
        (fun t => by simpa using hasDerivAt_const t (1 : ℝ))
      have h1 := hC (|C| + 1)
      rw [abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self C]
  · intro ha y v hy hv
    exact bounded_of_pos (a * lam) (mul_pos ha hlam) y v hy (fun t => by simpa using hv t)
