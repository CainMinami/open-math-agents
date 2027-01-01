import OMAStatements.S_mo_415333_c2
import Mathlib

namespace SinPowTwoAux

open Real

/-- `sin (2π · fract t) = sin (2π t)`. -/
lemma sin_two_pi_fract (t : ℝ) :
    Real.sin (2 * π * Int.fract t) = Real.sin (2 * π * t) := by
  have h : 2 * π * t = 2 * π * Int.fract t + (⌊t⌋ : ℝ) * (2 * π) := by
    rw [← Int.self_sub_floor t]; ring
  rw [h, Real.sin_add_int_mul_two_pi]

/-- `2^(n+1) = 2π · (2^n / π)`. -/
lemma pow_eq (n : ℕ) : (2 : ℝ) ^ (n + 1) = 2 * π * ((2 : ℝ) ^ n / π) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma bound (n : ℕ) (r : ℝ) :
    |Real.sin (2 * π * Int.fract ((2 : ℝ) ^ n * r)) - Real.sin ((2 : ℝ) ^ (n + 1))|
      ≤ (2 : ℝ) ^ (n + 1) * π * |r - 1 / π| := by
  rw [sin_two_pi_fract, show Real.sin ((2 : ℝ) ^ (n + 1)) = Real.sin (2 * π * ((2 : ℝ) ^ n / π)) by
    rw [← pow_eq]]
  refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
  have h : 2 * π * ((2 : ℝ) ^ n * r) - 2 * π * ((2 : ℝ) ^ n / π)
      = ((2 : ℝ) ^ (n + 1) * π) * (r - 1 / π) := by
    rw [pow_succ]; ring
  rw [h, abs_mul, abs_of_pos (by positivity)]

end SinPowTwoAux

theorem OMA.solution : type_of% @OMA.S_mo_415333_c2.main := by
  refine ⟨fun n => ?_, SinPowTwoAux.bound⟩
  have h := SinPowTwoAux.bound n (1 / Real.pi)
  rw [sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  rw [← h, mul_one_div]
