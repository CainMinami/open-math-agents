import OMAReductions.R_mo_408125_R1_H2_R1
import Mathlib

open OMA.S_mo_408125

private lemma three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_mo_408125_R1_H2_R1.H1 := by
  intro n t hn ht
  letI : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have hcop : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
  have hunit : IsUnit (2 : ZMod (3 ^ n)) := (ZMod.isUnit_iff_coprime 2 (3 ^ n)).mpr hcop
  have hmul1 : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 hunit
  have hcast : ((2 ^ t * invPow2 n t : ℕ) : ZMod (3 ^ n)) = ((1 : ℕ) : ZMod (3 ^ n)) := by
    dsimp [invPow2]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, ← mul_pow]
    simpa using congrArg (fun x : ZMod (3 ^ n) => x ^ t) hmul1
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have h3gt1 : 1 < 3 ^ n := by
    calc
      1 < 3 ^ 1 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  rw [Nat.mod_eq_of_lt h3gt1] at hval
  let m : ℕ := 2 ^ t * invPow2 n t
  let q : ℕ := m / 3 ^ n
  have hdiv : 3 ^ n * q + 1 = m := by
    have h := Nat.div_add_mod m (3 ^ n)
    change 3 ^ n * q + m % 3 ^ n = m at h
    rwa [hval] at h
  have hm8 : m % 8 = 0 := by
    dsimp [m]
    obtain ⟨d, rfl⟩ : ∃ d, t = d + 3 := ⟨t - 3, by omega⟩
    have : 2 ^ (d + 3) * invPow2 n (d + 3) = 8 * (2 ^ d * invPow2 n (d + 3)) := by
      rw [pow_add]
      ring
    omega
  have hq5 : 5 ≤ q := by
    have hmod8 : (3 ^ n * q + 1) % 8 = 0 := by rw [hdiv, hm8]
    rw [Nat.add_mod, Nat.mul_mod] at hmod8
    have hq_le : q % 8 ≤ q := Nat.mod_le q 8
    have hq_lt : q % 8 < 8 := Nat.mod_lt q (by decide)
    generalize hqr : q % 8 = qr at hmod8 hq_le hq_lt
    rcases three_pow_mod_eight n with h3 | h3 <;> rw [h3] at hmod8 <;> omega
  have hle : 3 ^ n * 5 ≤ 3 ^ n * q := Nat.mul_le_mul_left (3 ^ n) hq5
  change 5 * 3 ^ n < m
  omega
