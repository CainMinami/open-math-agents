import OMAReductions.R_mse_4644698_R2
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_mse_4644698_R2.H2 := by
  intro m D _
  have hconv :=
    ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius)
      (x := Nat.gcd m D)
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at hconv
  rw [← hconv, ArithmeticFunction.one_apply]
  by_cases h : Nat.gcd m D = 1
  · have hc : Nat.Coprime D m := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      exact h
    simp [h, hc]
  · have hc : ¬ Nat.Coprime D m := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      exact h
    simp [h, hc]
