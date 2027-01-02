import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3
import Mathlib

/-
Proof of `EulerSumOfPowers.eulers_sum_of_powers_conjecture.R3.H1` (Fermat 1640 & Euler 1770
two-term theorem for all `5 < k` divisible by `3` or `4`).
-/

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3.H1 := by
  intro k b a hk hdiv ha hsum
  have heq : a 0 ^ k + a 1 ^ k = b ^ k := by
    have hL : ∑ i : Fin 2, (a i) ^ k = a 0 ^ k + a 1 ^ k := by simp [Fin.sum_univ_two]
    rw [hL] at hsum
    exact hsum
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, zero_pow (by omega : k ≠ 0)] at heq
    have hpos : 0 < a 0 ^ k := Nat.pow_pos (ha 0)
    omega
  rcases hdiv with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h0 : a 0 ^ t ≠ 0 := (Nat.pow_pos (ha 0)).ne'
    have h1 : a 1 ^ t ≠ 0 := (Nat.pow_pos (ha 1)).ne'
    have hb : b ^ t ≠ 0 := (Nat.pow_pos hb_pos).ne'
    have h3 : (a 0 ^ t) ^ 3 + (a 1 ^ t) ^ 3 = (b ^ t) ^ 3 := by
      simpa only [← pow_mul, mul_comm t 3] using heq
    exact fermatLastTheoremThree (a 0 ^ t) (a 1 ^ t) (b ^ t) h0 h1 hb h3
  · have h0 : a 0 ^ t ≠ 0 := (Nat.pow_pos (ha 0)).ne'
    have h1 : a 1 ^ t ≠ 0 := (Nat.pow_pos (ha 1)).ne'
    have hb : b ^ t ≠ 0 := (Nat.pow_pos hb_pos).ne'
    have h4 : (a 0 ^ t) ^ 4 + (a 1 ^ t) ^ 4 = (b ^ t) ^ 4 := by
      simpa only [← pow_mul, mul_comm t 4] using heq
    exact fermatLastTheoremFour (a 0 ^ t) (a 1 ^ t) (b ^ t) h0 h1 hb h4
