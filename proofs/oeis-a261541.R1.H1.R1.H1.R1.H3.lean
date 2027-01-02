import OMAReductions.R_oeis_a261541_R1_H1_R1_H1_R1
import Mathlib

/-! Exact inclusion-exclusion for sextuplets on dyadic intervals. -/

open OMA.R_oeis_a261541_R1_H1_R1 Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a261541_R1_H1_R1_H1_R1.H3 := by
  intro T f P hp
  have point (t : ℕ) : (∑ d ∈ P.divisors, if d ∣ f t then moebius d else 0) =
      if (f t).Coprime P then (1:ℤ) else 0 := by
    have hn : (f t).gcd P ≠ 0 := by
      intro h
      have hd := Nat.gcd_dvd_right (f t) P
      rw [h] at hd
      exact hp (Nat.zero_dvd.mp hd)
    have he : {d ∈ P.divisors | d ∣ f t} = ((f t).gcd P).divisors := by
      ext d
      simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hp,hn,and_comm]
    rw [← sum_filter,he,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
    <;> simp only [Nat.coprime_iff_gcd_eq_one]
  calc
    _ = ∑ d ∈ P.divisors, ∑ t ∈ T, if d ∣ f t then moebius d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ t ∈ T, if (f t).Coprime P then (1:ℤ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => point t)
    _ = _ := by rw [← sum_filter]; simp
