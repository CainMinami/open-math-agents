import OMAStatements.S_mo_354324_c2
import Mathlib

namespace X2_354324

lemma zd (n : ℕ) (a : ℤ) (k : ℕ) : (n : ℤ) ∣ a ^ k - 1 ↔ ((a : ZMod n)) ^ k = 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero

lemma cop_dvd {m c : ℤ} {u : ℤ} (hc : IsCoprime m c) (h : m ∣ c * u) : m ∣ u :=
  hc.dvd_of_dvd_mul_left h

lemma dvd_of_mul (d e k : ℕ) (a : ℤ) (h : (d : ℤ) ∣ a ^ e - 1) (hk : e ∣ k) : (d : ℤ) ∣ a ^ k - 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_mul]
  exact h.trans (sub_one_dvd_pow_sub_one _ _)

lemma jagy (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (E : (343 : ℤ) * (7 ^ x - 1) = 243 * (3 ^ y - 1)) : False := by
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- step 1: 81 ∣ x
  have s1 : ((243 : ℕ) : ℤ) ∣ 7 ^ x - 1 := by
    have : ((243 : ℕ) : ℤ) ∣ 343 * (7 ^ x - 1) := by rw [E]; exact dvd_mul_right _ _
    exact cop_dvd (by norm_num [Int.isCoprime_iff_gcd_eq_one]) this
  have o1 : orderOf ((7 : ℤ) : ZMod 243) = 3 ^ (3 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [← zd]; norm_num
    · rw [← zd]; norm_num
  have h27 : 27 ∣ x := by
    have := orderOf_dvd_of_pow_eq_one ((zd 243 7 x).1 s1)
    rw [o1] at this
    exact (show 27 ∣ 3 ^ (3 + 1) by norm_num).trans this
  -- step 2: 81 ∣ y
  have s2 : ((811 : ℕ) : ℤ) ∣ 7 ^ x - 1 := dvd_of_mul 811 27 x 7 (by norm_num) h27
  have s2' : ((811 : ℕ) : ℤ) ∣ 3 ^ y - 1 := by
    have : ((811 : ℕ) : ℤ) ∣ 243 * (3 ^ y - 1) := by rw [← E]; exact s2.mul_left _
    exact cop_dvd (by norm_num [Int.isCoprime_iff_gcd_eq_one]) this
  have o2 : orderOf (((3 : ℤ) : ZMod 811) ^ 10) = 3 ^ (3 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [← Int.cast_pow, ← zd]; norm_num
    · rw [← Int.cast_pow, ← zd]; norm_num
  have h81 : 81 ∣ y := by
    have h := (zd 811 3 y).1 s2'
    have : (((3 : ℤ) : ZMod 811) ^ 10) ^ y = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
    have := orderOf_dvd_of_pow_eq_one this
    rw [o2] at this
    simpa using this
  -- step 3: 243 ∣ x
  have s3 : ((3889 : ℕ) : ℤ) ∣ 3 ^ y - 1 := dvd_of_mul 3889 81 y 3 (by norm_num) h81
  have s3' : ((3889 : ℕ) : ℤ) ∣ 7 ^ x - 1 := by
    have : ((3889 : ℕ) : ℤ) ∣ 343 * (7 ^ x - 1) := by rw [E]; exact s3.mul_left _
    exact cop_dvd (by norm_num [Int.isCoprime_iff_gcd_eq_one]) this
  have o3 : orderOf (((7 : ℤ) : ZMod 3889) ^ 8) = 3 ^ (4 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [← Int.cast_pow, ← zd]; norm_num
    · rw [← Int.cast_pow, ← zd]; norm_num
  have h243 : 243 ∣ x := by
    have h := (zd 3889 7 x).1 s3'
    have : (((7 : ℤ) : ZMod 3889) ^ 8) ^ x = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
    have := orderOf_dvd_of_pow_eq_one this
    rw [o3] at this
    simpa using this
  -- step 4: contradiction modulo 729
  have s4 : ((729 : ℕ) : ℤ) ∣ 7 ^ x - 1 := dvd_of_mul 729 243 x 7 (by norm_num) h243
  have s4' : (729 : ℤ) ∣ 243 * (3 ^ y - 1) := by rw [← E]; exact_mod_cast s4.mul_left _
  have h3 : (3 : ℤ) ∣ 3 ^ y - 1 := by
    obtain ⟨k, hk⟩ := s4'
    exact ⟨k, by linarith⟩
  have h3' : (3 : ℤ) ∣ 3 ^ y := dvd_pow_self 3 hy.ne'
  have : (3 : ℤ) ∣ 1 := by
    have := dvd_sub h3' h3
    simpa using this
  norm_num at this

end X2_354324

open X2_354324 in
theorem OMA.solution : type_of% @OMA.S_mo_354324_c2.main := by
  intro a b
  constructor
  · intro h
    have h7 : (7 : ℤ) ^ a = 3 ^ b + 100 := by linarith
    by_cases ha : a ≤ 2
    · exfalso
      have : (3 : ℤ) ^ b > 0 := by positivity
      interval_cases a <;> norm_num at h7 <;> linarith
    have ha3 : 3 ≤ a := by omega
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 3 := ⟨a - 3, by omega⟩
    have hbig : (7 : ℤ) ^ (x + 3) ≥ 343 := by
      rw [pow_add]; have : (7 : ℤ) ^ x ≥ 1 := one_le_pow₀ (by norm_num); nlinarith
    by_cases hb : b ≤ 4
    · exfalso
      interval_cases b <;> norm_num at h7 <;> [skip; skip; skip; skip; skip] <;> omega
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 5 := ⟨b - 5, by omega⟩
    have E : (343 : ℤ) * (7 ^ x - 1) = 243 * (3 ^ y - 1) := by
      rw [pow_add, pow_add] at h7; linarith
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      have : (3 : ℤ) ^ y = 1 := by simp at E; linarith
      have hy : y = 0 := by
        by_contra hy
        have : (3 : ℤ) ^ y ≥ 3 := by
          calc (3 : ℤ) ^ y ≥ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 3 := by norm_num
        linarith
      exact ⟨rfl, by omega⟩
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      exfalso
      have : (7 : ℤ) ^ x ≥ 7 := by
        calc (7 : ℤ) ^ x ≥ 7 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 7 := by norm_num
      simp at E; linarith
    exact (jagy x y hx hy E).elim
  · rintro ⟨rfl, rfl⟩; norm_num
