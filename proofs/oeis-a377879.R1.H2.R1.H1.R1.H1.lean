import OMAReductions.R_oeis_a377879_R1_H2_R1_H1_R1
import Mathlib

/-! Arithmetic obstructions to a squared largest prime. -/
open ArithmeticFunction Finset

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a377879_R1_H2_R1_H1_R1.H1 := by
  intro A x hA hx hdef d hd hdv
  obtain ⟨b,hb⟩ := hdv
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
  have hbx : b < x := by nlinarith
  have hsub : ({b,x} : Finset ℕ) ⊆ x.divisors := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨⟨d,by rw [hb, mul_comm]⟩,hx.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hx.ne'⟩
  have hsum := sum_le_sum_of_subset (f := fun u => u) hsub
  rw [sum_insert (by simp [hbx.ne]), sum_singleton] at hsum
  rw [sigma_one_apply] at hdef
  have hl := (Nat.mul_le_mul_left (A-1) hsum).trans_lt hdef
  have he : (A-1)*(b+x) + (b+x) = A*(b+x) := by
    rw [← Nat.succ_mul, show (A-1).succ = A by omega]
  by_contra! hc
  have hh := Nat.mul_le_mul_right b (show d+1 ≤ A by omega)
  nlinarith
