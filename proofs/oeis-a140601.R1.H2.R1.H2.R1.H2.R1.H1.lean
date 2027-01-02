import OMAReductions.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Cancel the factorials to replace the normalized row test by two factorial products. -/

open OMA.R_oeis_a140601_R1_H2_R1 (fixed_offset_iff)

theorem OMA.solution : OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b y hab hby
  let d := b-a
  let C := d.factorial * (y-b).factorial * a.factorial * b.factorial
  have hC : 0 < C := by unfold C; positivity
  have h₁ : (a+b).choose a * a.factorial * b.factorial = (a+b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b by omega)
  have h₂ : b.choose (b-a) * d.factorial * a.factorial = b.factorial := by
    simpa only [show b-(b-a) = a by omega] using
      Nat.choose_mul_factorial_mul_factorial (show b-a ≤ b by omega)
  have h₃ := Nat.choose_mul_factorial_mul_factorial hby
  have e : (b.descFactorial (b-a) + y.descFactorial (b-a)) *
      (y-b).factorial * (a+b).factorial =
      ((b.choose (b-a) + y.choose (b-a)) * (a+b).choose a) * C := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,← h₁]
    unfold C d
    ring
  have f : y.factorial * b.factorial = y.choose b * b.choose (b-a) * C := by
    calc
      _ = (y.choose b*b.factorial*(y-b).factorial) *
          (b.choose (b-a)*d.factorial*a.factorial) := by rw [h₂,h₃]
      _ = _ := by unfold C; ring
  rw [e,f]
  exact mul_dvd_mul_iff_right hC.ne'
