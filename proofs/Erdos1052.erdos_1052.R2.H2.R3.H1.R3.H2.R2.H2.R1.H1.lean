import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H1
-- Credit: @quenzburn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H1 := by
  intro q hq h3 h
  have he := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h, mul_one] at he
  have h3' : 3 ≤ (1 + q).factorization 2 := by
    by_contra hc
    have := Nat.pow_le_pow_right two_pos (by omega : (1 + q).factorization 2 ≤ 2)
    omega
  exact ⟨h3', (Nat.prime_of_pow_sub_one_prime (a := 2) (by omega)
    (by rwa [he, Nat.add_sub_cancel_left])).2⟩
