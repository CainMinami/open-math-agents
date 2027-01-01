import OMAReductions.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro q k x y hp hq hk hx eq
  have hm := (OMA.R_oeis_a388020_R2.geom_mod4 q k).1 hq
  have even : 2 ∣ ∑ i ∈ range (k+1), q^i := by omega
  obtain ⟨f, hf⟩ := even
  have co : f.Coprime (q^k) := by
    apply Nat.Coprime.pow_right k
    have df : f ∣ ∑ i ∈ range (k+1), q^i := by
      rw [hf]
      exact dvd_mul_left _ _
    apply Nat.Coprime.of_dvd_left df
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    exact (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)
  have he : f*y = q^k*x := by
    rw [hf, mul_assoc, mul_assoc] at eq
    exact Nat.mul_left_cancel (by decide : 0 < 2) eq
  have dv : q^k ∣ y := co.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := dv
  have qpos : 0 < q^k := pow_pos hp.pos _
  have hf' : x = f*t := by
    apply Nat.mul_left_cancel qpos
    rw [← he, ht]
    ring
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, mul_zero] at hf'
    omega
  have hg : Nat.gcd x y = t := by
    rw [hf', ht, Nat.gcd_mul_right, co.gcd_eq_one, one_mul]
  rw [hg, hf', ht, Nat.mul_div_cancel _ tp, Nat.mul_div_cancel _ tp, hf]
  exact ⟨rfl, rfl⟩
