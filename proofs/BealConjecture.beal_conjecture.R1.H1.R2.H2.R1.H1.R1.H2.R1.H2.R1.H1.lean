import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

set_option synthInstance.maxSize 1000 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hlo hhi _ _ _ hs4 _ _ _ _ hus _ h3 h7 _ _ _ _ hS _ _ hQ
  have key : ∀ s < 11, ∀ u < 601, ¬ 3 ∣ s ∧ ¬ 7 ∣ s ∧ 300 < u ∧ u < s ^ 3 ∧ s ^ 3 < 2 * u ∧
      u.gcd s = 1 → Nat.nthRoot 3 ((u ^ 7 + (s ^ 3 - u) ^ 7) / s ^ 3) ^ 3 ≠
        (u ^ 7 + (s ^ 3 - u) ^ 7) / s ^ 3 := by
    decide +kernel
  have hs : s < 11 := by
    by_contra h
    have : 11 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  apply key s hs u (by omega) ⟨h3, h7, hlo, by omega, by omega, hus⟩
  rw [show s ^ 3 - u = v by omega, ← hS, hQ, Nat.nthRoot_pow (by omega)]
