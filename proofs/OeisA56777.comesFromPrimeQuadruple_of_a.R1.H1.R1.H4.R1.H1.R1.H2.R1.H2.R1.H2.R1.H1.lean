import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The possible products jump over the entire interval when the exponent is at least three. -/

private lemma noCube (n p q b : ℕ) (hl : 1200 < n) (hu : n ≤ 2400)
    (hpq : p < q) (hp : p % 4 = 3) (hq : q % 4 = 3)
    (hb : 3 ≤ b) (he : n + 12 = p * q ^ b) : False := by
  have h3 : 3 ≤ p := by omega
  have hq7 : q = 7 := by
    by_contra h
    have h11 : 11 ≤ q := by omega
    have hpow := (Nat.pow_le_pow_left h11 3).trans (Nat.pow_le_pow_right (by omega) hb)
    have := Nat.mul_le_mul h3 hpow
    norm_num at this
    omega
  have hp3 : p = 3 := by omega
  subst p q
  by_cases hb4 : 4 ≤ b
  · have := Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) hb4
    norm_num at this
    omega
  · have hb3 : b = 3 := by omega
    subst b
    norm_num at he
    omega

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q b hl hu _ ha _ _ _ _ _ _ _ hprime hpq hp hq hb he
  by_cases hb3 : 3 ≤ b
  · exact noCube n p q b hl hu hpq hp hq hb3 he
  have hb2 : b = 2 := by omega
  subst b
  have h3 : 3 ≤ p := by omega
  have h19 : 19 ≤ q := by
    by_contra h
    have hn : q ≠ 15 := fun heq => absurd (heq ▸ hprime : Nat.Prime 15) (by norm_num)
    have h11 : q ≤ 11 := by omega
    have hprod := Nat.mul_le_mul (by omega : p ≤ 10) (Nat.pow_le_pow_left h11 2)
    norm_num at hprod
    omega
  have hp3 : p = 3 := by
    by_contra h
    have hprod := Nat.mul_le_mul (by omega : 7 ≤ p) (Nat.pow_le_pow_left h19 2)
    norm_num at hprod
    omega
  subst p
  have hq28 : q ≤ 28 := by
    by_contra h
    have hprod := Nat.pow_le_pow_left (by omega : 29 ≤ q) 2
    norm_num at hprod
    omega
  have hn : q ≠ 27 := fun heq => absurd (heq ▸ hprime : Nat.Prime 27) (by norm_num)
  have hq23 : q = 23 := by
    by_contra h
    have hq19 : q = 19 := by omega
    subst q
    norm_num at he
    omega
  subst q
  norm_num at he
  have hn' : n = 1575 := by omega
  subst n
  have ht := ha.2.2.1
  rw [show 1575+12 = 3 * 23^2 from rfl, show 1575 = (3^2 * 5^2) * 7 from rfl,
    Nat.totient_mul (by decide : Nat.Coprime 3 (23^2)),
    Nat.totient_mul (by decide : Nat.Coprime (3^2 * 5^2) 7),
    Nat.totient_mul (by decide : Nat.Coprime (3^2) (5^2)),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 23) (by decide : 0 < 2),
    Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide : 0 < 2),
    Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 7)] at ht
  norm_num at ht
