import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R3
-- Credit: @Zauberio

/-!
# Polynomial Budget Closure for Pure-NAND Basis Compilation (`R2.H3.R1.H2.R1.H2.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H3`:
for every `d : ℕ`, choosing `d' := max (d + 3) (5 * d + 8)` gives
`3 + 5 * ((n + 1) ^ d + d) ≤ (n + 1) ^ d' + d'` for all `n : ℕ`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H3

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H3 := by
  intro d
  refine ⟨max (d + 3) (5 * d + 8), fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [zero_add, one_pow]
    omega
  · have hge2 : 2 ≤ n + 1 := by omega
    have hpow1 : (n + 1) ^ (d + 3) ≤ (n + 1) ^ max (d + 3) (5 * d + 8) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h8 : 8 ≤ (n + 1) ^ 3 := by
      have : 2 ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left hge2 3
      omega
    have hmul : 5 * (n + 1) ^ d ≤ (n + 1) ^ (d + 3) := by
      rw [pow_add]
      nlinarith [Nat.one_le_pow d (n + 1) (by omega)]
    have hlin : 3 + 5 * d ≤ max (d + 3) (5 * d + 8) := by omega
    omega

end OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H3 :=
  OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H3.h3_main
