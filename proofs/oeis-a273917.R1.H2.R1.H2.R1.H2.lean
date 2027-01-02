import OMAReductions.R_oeis_a273917_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a273917_R1_H2_R1_H2_R1.H2 := by
  intro s m hs good eq
  have sm : s ∣ m := by
    rcases eq with h | h
    · rw [h]
    · rw [h]; exact dvd_mul_left s 3
  have mp : 0 < m := by omega
  constructor
  · intro p hp hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have ps : p ∣ s := by
      rcases eq with h | h
      · rwa [h] at dv
      · rw [h] at dv
        rcases pr.dvd_mul.mp dv with hd | hd
        · have : p = 3 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp hd
          omega
        · exact hd
    have := good p ps
    omega
  · have pr := Nat.minFac_prime (show s ≠ 1 by omega)
    exact ⟨s.minFac,Nat.mem_primeFactors.mpr
      ⟨pr,dvd_trans (Nat.minFac_dvd s) sm,mp.ne'⟩,good _ (Nat.minFac_dvd s)⟩
