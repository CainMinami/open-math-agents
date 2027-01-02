import OMAReductions.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a348320

theorem OMA.solution : OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n k lo hi hk hp
  let L := (Nat.digits 10 (n^k)).length
  have low : k+k < L := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
    rw [show k+k = 2*k by omega,pow_mul]
    exact Nat.pow_le_pow_left (by norm_num; omega) _
  have up : L ≤ 3*k := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num; omega) (by omega)
  let t := L-(k+k)
  have ht : L = k+t+k := by unfold t; omega
  refine ⟨t,by omega,by omega,ht,?_⟩
  rcases Nat.even_or_odd t with even|odd
  · right
    have ev : Even (Nat.digits 10 (n^k)).length := by
      obtain ⟨u,h⟩ := even
      exact ⟨k+u,show L=k+u+(k+u) by omega⟩
    exact (show Nat.Prime 11 by decide).dvd_of_dvd_pow
      (Nat.eleven_dvd_of_palindrome (List.Palindrome.iff_reverse_eq.mpr hp) ev)
  · exact Or.inl odd

