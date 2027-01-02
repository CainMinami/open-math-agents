import OMAReductions.R_oeis_a199307_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a199307_R2_H3_R1.H2 := by
  intro n p hp pd a ha hpa odd np
  let q := a.minFac
  let b := a/q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qe : q*b = a := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hb : 1 < b := hq.two_le.trans (Nat.minFac_le_div (by omega) np)
  have cb : ¬ b.Prime := by
    intro pr
    rw [OMA.R_oeis_a199307_R2_H3_R1.peel a ha] at odd
    change Odd (b.primeFactorsList.length+1) at odd
    rw [Nat.primeFactorsList_prime pr] at odd
    exact (by decide : ¬ Odd (1+1 : ℕ)) odd
  have e : p*q*b = n := by rw [mul_assoc,qe];exact Nat.mul_div_cancel' pd
  have val : n/(p*q) = b := by rw [← e];exact Nat.mul_div_cancel_left b (mul_pos hp.pos hq.pos)
  have le : q ≤ b.minFac := by
    have dv : b ∣ a := ⟨q,by rw [mul_comm];exact qe.symm⟩
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans dv)
  have size := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) cb)
  refine ⟨q,hq,hpa,?_,⟨b,e.symm⟩,by rw [val];exact size,by rw [val];exact le,by rw [val];exact cb⟩
  calc
    q^3 = q*q^2 := by ring
    _ ≤ p*q*b := Nat.mul_le_mul (by simpa using Nat.mul_le_mul_right q hp.one_le) size
    _ = n := e
