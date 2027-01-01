import OMAStatements.S_arxiv_1908_09677_c2
import Mathlib

namespace W04

open OMA.S_arxiv_1908_09677_c2

lemma chi_add (w z γ : ℂ) :
    chi w (z + γ) = chi w z * Complex.exp (2 * Real.pi * Complex.I * (((starRingEnd ℂ) w * γ).re : ℂ)) := by
  unfold chi
  rw [← Complex.exp_add, mul_add, Complex.add_re]
  push_cast
  ring_nf

lemma exp_one_iff (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (x : ℂ) = n := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

lemma dline (w z v : ℂ) :
    HasDerivAt (fun t : ℝ => chi w (z + t * v))
      (2 * Real.pi * Complex.I * (((starRingEnd ℂ) w * v).re : ℂ) * chi w z) 0 := by
  have e : (fun t : ℝ => chi w (z + t * v)) = fun t : ℝ =>
      chi w z * Complex.exp (2 * Real.pi * Complex.I *
        ((t * ((starRingEnd ℂ) w * v).re : ℝ) : ℂ)) := by
    funext t
    rw [chi_add]
    congr 2
    congr 1
    simp [mul_comm, mul_left_comm]
    ring
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => t * ((starRingEnd ℂ) w * v).re)
      (((starRingEnd ℂ) w * v).re) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (((starRingEnd ℂ) w * v).re)
  have h2 := (h1.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp.const_mul (chi w z)
  refine h2.congr_deriv ?_
  simp
  ring

end W04

open OMA.S_arxiv_1908_09677_c2 W04 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_09677_c2.main := by
  intro L w
  refine ⟨⟨fun h γ hγ => ?_, fun h γ hγ z => ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · have := h γ hγ 0
    rw [chi_add] at this
    have h0 : chi w 0 = 1 := by simp [chi]
    rw [h0, one_mul] at this
    exact (exp_one_iff _).mp this
  · rw [chi_add, (exp_one_iff _).mpr (h γ hγ), mul_one]
  · have := dline w z 1
    simp only [mul_one] at this
    refine this.congr_deriv ?_
    simp
  · have := dline w z Complex.I
    refine this.congr_deriv ?_
    simp
