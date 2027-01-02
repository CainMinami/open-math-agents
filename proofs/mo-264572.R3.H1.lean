import OMAReductions.R_mo_264572_R3
import Mathlib
-- Credit: @GusEllerm

open Real
theorem OMA.solution : OMA.R_mo_264572_R3.H1 := by
  intro x hx
  have h0 : 0 < arctan x := arctan_pos.mpr hx
  have h1 : arctan x ≤ x := by
    simpa [tan_arctan] using le_tan h0.le (arctan_lt_pi_div_two x)
  have hs : 0 < 1 + x ^ 2 := by positivity
  have h2 : x / (1 + x ^ 2) ≤ arctan x := by
    have h := mul_le_mul (sin_le h0.le) (cos_le_one (arctan x))
      (cos_arctan_pos x).le h0.le
    rw [sin_arctan, cos_arctan, div_mul_div_comm, mul_one, mul_one,
      mul_self_sqrt hs.le] at h
    exact h
  refine ⟨div_le_div_of_nonneg_left pi_pos.le h0 h1, ?_⟩
  rw [show π / x + π * x = π / (x / (1 + x ^ 2)) by field_simp]
  exact div_le_div_of_nonneg_left pi_pos.le (div_pos hx hs) h2
