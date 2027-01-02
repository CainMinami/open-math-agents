import OMAReductions.R_oeis_a339579_R2_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H1_R1.H1 := by
  intro S D P hd
  have eq (n : ℕ) :
      (∑ d ∈ D.divisors, if d ∣ P n then μ d else 0) =
      if D.Coprime (P n) then (1:ℤ) else 0 := by
    have fil : (D.divisors.filter fun d => d ∣ P n) = (Nat.gcd D (P n)).divisors := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hd,Nat.gcd_ne_zero_left hd,
        ne_eq,not_false_eq_true,and_true]
    rw [← sum_filter,fil,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  calc
    _ = ∑ d ∈ D.divisors, ∑ n ∈ S, if d ∣ P n then μ d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp_rw [eq]
      rw [sum_boole]
