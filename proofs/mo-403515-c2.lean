import OMAStatements.S_mo_403515_c2
import Mathlib

namespace MO403515D

lemma d1 (b x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => Real.cos (b * Real.log y))
      (-Real.sin (b * Real.log x) * (b * x⁻¹)) x :=
  ((Real.hasDerivAt_log hx).const_mul b).cos

lemma d2 (b x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => -Real.sin (b * Real.log y) * (b * y⁻¹))
      (-(Real.cos (b * Real.log x) * (b * x⁻¹)) * (b * x⁻¹)
        + -Real.sin (b * Real.log x) * (b * (-(x ^ 2)⁻¹))) x := by
  have h1 := (((Real.hasDerivAt_log hx).const_mul b).sin).neg
  have h2 := (hasDerivAt_inv hx).const_mul b
  exact h1.mul h2

end MO403515D

theorem OMA.solution : type_of% @OMA.S_mo_403515_c2.main := by
  intro b hb
  refine ⟨fun x hx => ?_, fun ω hω => ?_⟩
  · have hx0 : x ≠ 0 := hx.ne'
    have hd : deriv (fun y => Real.cos (b * Real.log y)) =ᶠ[nhds x]
        (fun y => -Real.sin (b * Real.log y) * (b * y⁻¹)) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (MO403515D.d1 b y hy.ne').deriv
    rw [hd.deriv_eq, (MO403515D.d2 b x hx0).deriv, (MO403515D.d1 b x hx0).deriv]
    field_simp
    ring
  · constructor
    · intro h
      have h1 := h 1 one_pos
      rw [mul_one, Real.log_one, mul_zero, Real.cos_zero, Real.cos_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, ?_⟩
      have : Real.log ω = 2 * Real.pi * n / b := by
        field_simp
        linarith
      rw [← this, Real.exp_log hω]
    · rintro ⟨k, rfl⟩ x hx
      rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]
      have : b * (2 * Real.pi * k / b + Real.log x) = b * Real.log x + k * (2 * Real.pi) := by
        field_simp
        ring
      rw [this, Real.cos_add_int_mul_two_pi]
