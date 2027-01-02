import OMAReductions.R_mo_188826_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.R_mo_188826_R1_H2_R1

/-- Case k = 0 (n + 1 = 2·m): small cases m ≤ 11 are eliminated, p ≡ 5 (mod 8),
    and the sign (-1)^(n/2 + 1) simplifies to -1. -/
def H1 : Prop :=
  ∀ n m p : ℕ, n + 1 = 2 * m → Odd m → 13 ≤ m →
    (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → p = 2 * n * (n + 1) + 1 → p.Prime →
    p % 8 = 5 → (2 : ZMod p) ^ n = -(2 * n + 1 : ZMod p) →
    ∃ d : ℕ, (d ∣ n ∨ d ∣ m) ∧ ¬ (d ^ n ≡ 1 [MOD p])

/-- Case 1 ≤ k (32 ∣ n + 1): forces 3 ≤ m, 95 ≤ n, p ≡ 1 (mod 64),
    and the sign (-1)^(n/2 + 1) simplifies to +1. -/
def H2 : Prop :=
  ∀ n k m p : ℕ, 1 ≤ k → n + 1 = 2 ^ (4 * k + 1) * m → Odd m → 3 ≤ m → 95 ≤ n →
    (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → p = 2 * n * (n + 1) + 1 → p.Prime →
    p % 64 = 1 → (2 : ZMod p) ^ n = (2 * n + 1 : ZMod p) →
    ∃ d : ℕ, (d ∣ n ∨ d ∣ m) ∧ ¬ (d ^ n ≡ 1 [MOD p])

theorem main : H1 → H2 → OMA.R_mo_188826_R1.H2 := by
  intro h1 h2 n k m p hnp hodd hm5 hp hpr hpow
  have hm3 : 3 ≤ m := by
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases k with _ | k'
  · -- k = 0
    simp only [mul_zero, zero_add, pow_one] at hnp
    have hndiv : n / 2 + 1 = m := by omega
    rw [hndiv, hodd.neg_one_pow, neg_one_mul] at hpow
    have hp8 : p % 8 = 5 := by
      obtain ⟨t, ht⟩ := hodd
      have : p = 8 * (4 * t ^ 2 + 3 * t) + 5 := by
        have hn_eq : n = 4 * t + 1 := by omega
        rw [hp, hnp, hn_eq, ht]; ring
      omega
    by_cases hm13 : 13 ≤ m
    · exact h1 n m p hnp hodd hm13 hm5 hp hpr hp8 hpow
    · have hm_cases : m = 3 ∨ m = 5 ∨ m = 9 := by
        obtain ⟨t, ht⟩ := hodd
        omega
      rcases hm_cases with rfl | rfl | rfl
      · have hn5 : n = 5 := by omega
        subst hn5
        have hp61 : p = 61 := by omega
        subst hp61
        exact absurd hpow (by decide)
      · have hn9 : n = 9 := by omega
        subst hn9
        have hp181 : p = 181 := by omega
        subst hp181
        exact absurd hpow (by decide)
      · have hn17 : n = 17 := by omega
        subst hn17
        have hp613 : p = 613 := by omega
        subst hp613
        exact absurd hpow (by decide)
  · -- k = k' + 1 ≥ 1
    have h32_pow : 32 ∣ 2 ^ (4 * (k' + 1) + 1) := by
      have : 2 ^ 5 ∣ 2 ^ (4 * (k' + 1) + 1) := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have h32_np : 32 ∣ n + 1 := hnp ▸ dvd_mul_of_dvd_left h32_pow m
    have h32_le : 32 ≤ 2 ^ (4 * (k' + 1) + 1) := Nat.le_of_dvd (by positivity) h32_pow
    have hn95 : 95 ≤ n := by nlinarith
    have heven_exp : Even (n / 2 + 1) := by
      obtain ⟨q, hq⟩ := h32_np
      have hq1 : 1 ≤ q := by omega
      exact ⟨8 * q, by omega⟩
    rw [heven_exp.neg_one_pow, one_mul] at hpow
    have hp64 : p % 64 = 1 := by
      obtain ⟨q, hq⟩ := h32_np
      have : p = 64 * (n * q) + 1 := by rw [hp, hq]; ring
      omega
    exact h2 n (k' + 1) m p (by omega) hnp hodd hm3 hn95 hm5 hp hpr hp64 hpow

end OMA.R_mo_188826_R1_H2_R1
