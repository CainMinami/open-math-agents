import OMAReductions.R_oeis_a199307_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a199307_R2_H3_R1.H1 := by
  intro n hn even p a
  have np : ¬ n.Prime := by
    intro h
    rw [Nat.primeFactorsList_prime h] at even
    exact even (by exact odd_one)
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ n := Nat.minFac_dvd _
  have ae := Nat.mul_div_cancel' dv
  have high : 1 < a := pr.two_le.trans (Nat.minFac_le_div (by omega) np)
  refine ⟨pr,dv,Nat.minFac_sq_le_self (by omega) np,high,?_,?_⟩
  · have ad : a ∣ n := ⟨p,by rw [mul_comm];exact ae.symm⟩
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
      ((Nat.minFac_dvd a).trans ad)
  · rw [Nat.not_odd_iff_even,Nat.even_iff] at even
    rw [← Nat.not_even_iff_odd,Nat.even_iff]
    rw [OMA.R_oeis_a199307_R2_H3_R1.peel n hn] at even
    change (a.primeFactorsList.length+1)%2=0 at even
    omega
