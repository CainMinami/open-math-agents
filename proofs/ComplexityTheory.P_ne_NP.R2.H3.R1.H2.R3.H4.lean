import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3
-- Credit: @Zauberio

/-!
# Asymptotic Sparsity Threshold (`R2.H3.R1.H2.R3.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H4`:
for all `n ≥ 18`,
`2 ^ ((n + 1) ^ 4 + 1) * 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n)`.

Proof: reduces via `pow_add` and `Nat.pow_le_pow_right` to `(n + 1) ^ 4 + 1 ≤ 2 ^ (n - 1)`
for all `n ≥ 18`, proved by induction from the sharp threshold `19 ^ 4 + 1 = 130322 ≤ 131072 = 2 ^ 17`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R3_H4

private lemma poly_le_exp (n : ℕ) (hn : 18 ≤ n) :
    (n + 1) ^ 4 + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1 + 1) ^ 4 + 1 ≤ 2 * ((k + 1) ^ 4 + 1) := by
      have hk18 : 18 ≤ k := hk
      have h1 : (k + 1) ^ 2 ≥ 19 ^ 2 := by nlinarith
      have h2 : (k + 1) ^ 3 ≥ 19 ^ 3 := by nlinarith
      nlinarith
    have hexp : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    omega

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H4 := by
  intro n hn
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hle := poly_le_exp n hn
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    omega
  omega

end OMA.Proof_R2_H3_R1_H2_R3_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3.H4 :=
  OMA.Proof_R2_H3_R1_H2_R3_H4.h4_main
