import OMAStatements.S_mo_239046_c2
import Mathlib.Init

open OMA.S_mo_239046_c2

theorem OMA.solution : type_of% @OMA.S_mo_239046_c2.main := by
  intro m q N r hm hq hN hr
  let t := q ^ r
  have hrt : r < t := Nat.lt_pow_self hq
  have ht : 4 * N < t := Nat.lt_of_le_of_lt hr hrt
  have ht1 : 1 < t := by omega
  have ht0 : 0 < t := by omega
  have h6 : 1 < t ^ 6 := Nat.one_lt_pow (by decide) ht1
  have hpos : 0 < t ^ 6 - 1 := by omega
  have hnum : 0 < numerator t :=
    Nat.mul_pos (Nat.mul_pos (by decide) ht0) hpos
  have small : N * numerator t < denominator t := by
    have h1 := Nat.mul_lt_mul_of_pos_right ht ht0
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hpos
    have hu : N * numerator t = 4 * N * t * (t ^ 6 - 1) := by
      unfold numerator
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm N 4]
    have hv : t * t * (t ^ 6 - 1) = t ^ 8 - t ^ 2 := by
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_two, ← Nat.pow_add]
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht0
    rw [hu]
    rw [hv] at h2
    unfold denominator
    omega
  have hm0 : m ≠ 0 := by omega
  have hp := Nat.pow_lt_pow_left small hm0
  rw [Nat.mul_pow] at hp
  exact ⟨by omega, hnum, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_self_pow hm0 N)) hp⟩
