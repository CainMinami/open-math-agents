import OMAStatements.S_arxiv_2005_11661_c2
import Mathlib

namespace W05a

lemma dsin (k c : ℝ) : ∀ s : ℝ, HasDerivAt (fun r => c * Real.sin (k * r)) (c * (Real.cos (k * s) * k)) s := by
  intro s
  have h := ((hasDerivAt_id s).const_mul k).sin
  simp only [id, mul_one] at h
  exact h.const_mul c

lemma dcos (k c : ℝ) (s : ℝ) :
    HasDerivAt (fun r => c * (Real.cos (k * r) * k)) (c * (-Real.sin (k * s) * k * k)) s := by
  have h := ((hasDerivAt_id s).const_mul k).cos
  simp only [id, mul_one] at h
  have h2 := (h.mul_const k).const_mul c
  convert h2 using 1

lemma dexp (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s) * b) (Real.exp (a * t) * a * b) t := by
  have h := ((hasDerivAt_id t).const_mul a).exp
  simp only [id, mul_one] at h
  have h2 := h.mul_const b
  convert h2 using 1

end W05a

open OMA.S_arxiv_2005_11661_c2 W05a in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_11661_c2.main := by
  intro ν
  refine ⟨fun f => ?_, fun k => ?_⟩
  · intro t x y
    simp
  · intro t x y
    set c := Real.exp (-(ν * k ^ 2) * t) with hc
    have h1 : deriv (fun s => Real.exp (-(ν * k ^ 2) * s) * Real.sin (k * y)) t =
        Real.exp (-(ν * k ^ 2) * t) * (-(ν * k ^ 2)) * Real.sin (k * y) :=
      (dexp _ _ t).deriv
    have h2 : (fun r => Real.exp (-(ν * k ^ 2) * t) * Real.sin (k * r)) =
        fun r => c * Real.sin (k * r) := rfl
    have h3 : (fun s => deriv (fun r => c * Real.sin (k * r)) s) =
        fun s => c * (Real.cos (k * s) * k) := by
      funext s
      exact (dsin k c s).deriv
    have h4 : deriv (fun s => c * (Real.cos (k * s) * k)) y =
        c * (-Real.sin (k * y) * k * k) := (dcos k c y).deriv
    refine ⟨?_, ?_, ?_⟩
    · simp only [deriv_const', mul_zero, zero_mul, add_zero, h1]
      rw [h2, h3, h4]
      ring
    · simp
    · simp
