import OMAReductions.R_OeisA210186_conjecture_2_R2_H1_R1
import Mathlib

/-! Primorial band estimates. -/

open Finset

theorem OMA.solution : OMA.R_OeisA210186_conjecture_2_R2_H1_R1.H2 := by
  intro u S T hu hs ht count
  have power (p) (hp : p ∈ T) : u^17 ≤ p^18 := by
    have h : 3*u ≤ 4*p := by have := ht p hp; omega
    have k : 4^18 ≤ 3^18*u := by omega
    apply le_of_mul_le_mul_left _ (show (0:ℕ) < 4^18 by decide)
    calc
      _ ≤ (3^18*u)*u^17 := Nat.mul_le_mul_right _ k
      _ = (3*u)^18 := by rw [mul_pow]; ring
      _ ≤ (4*p)^18 := Nat.pow_le_pow_left h _
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ (∏ _p ∈ S, u)^17 :=
      Nat.pow_le_pow_left (prod_le_prod' fun p h => (hs p h).le) _
    _ = (u^17)^S.card := by rw [prod_const,← pow_mul,← pow_mul,mul_comm]
    _ ≤ (u^17)^(2*T.card) := Nat.pow_le_pow_right (by positivity) count
    _ = (∏ _p ∈ T, u^17)^2 := by rw [prod_const,mul_comm 2,pow_mul]
    _ ≤ (∏ p ∈ T, p^18)^2 := Nat.pow_le_pow_left (prod_le_prod' power) _
    _ = _ := by rw [prod_pow,← pow_mul]
