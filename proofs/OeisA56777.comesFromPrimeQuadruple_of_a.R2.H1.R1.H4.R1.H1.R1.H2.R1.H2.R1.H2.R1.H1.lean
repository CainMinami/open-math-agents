import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q b hl hu _ _ _ _ _ _ _ _ _ _ hpq hp hq hb he
  exact noCube n p q b hl hu hpq hp hq hb he
