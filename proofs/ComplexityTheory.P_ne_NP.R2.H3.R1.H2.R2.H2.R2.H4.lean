import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2
-- Credit: @Zauberio

/-!
# Explicit Parameter & Budget Choice for `k ≤ 2` Closure (`R2.H3.R1.H2.R2.H2.R2.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H4`:
taking `n := max N 100` and `r := Nat.log 2 ((n + 1)^2 + 3) + 1`, we satisfy all six bounds:
`N ≤ n`, `1 ≤ r`, `r + r ≤ n`, `32 * 2^r ≤ 2^n`, `((n + 1)^2 + 2) + 1 ≤ 2^r`, and
`32 * 2^r * (r + 1) ≤ (r + 1) * n^3`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H4

private lemma quad_lt_pow_half (m : ℕ) (hm : 50 ≤ m) :
    (2 * m + 2) ^ 2 + 3 < 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 2) ^ 2 + 3 ≤ 2 * ((2 * k + 2) ^ 2 + 3) := by nlinarith
    have hexp : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    omega

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H4 := by
  intro N
  let n := max N 100
  let M := (n + 1) ^ 2 + 3
  let r := Nat.log 2 M + 1
  have hnN : N ≤ n := le_max_left N 100
  have hn100 : 100 ≤ n := le_max_right N 100
  have hM_lt : M < 2 ^ r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hpow_le : 2 ^ (Nat.log 2 M) ≤ M := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have h2r_le : 2 ^ r ≤ 2 * M := by
    have : 2 ^ r = 2 * 2 ^ (Nat.log 2 M) := by rw [pow_succ]; ring
    omega
  have hm50 : 50 ≤ n / 2 := by omega
  have hM_lt_half : M < 2 ^ (n / 2 - 1) := by
    have hle : M ≤ (2 * (n / 2) + 2) ^ 2 + 3 := by
      have : n + 1 ≤ 2 * (n / 2) + 2 := by omega
      dsimp only [M]
      nlinarith
    exact lt_of_le_of_lt hle (quad_lt_pow_half (n / 2) hm50)
  have hlog_lt : Nat.log 2 M < n / 2 - 1 :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : M ≠ 0)).mpr hM_lt_half
  have h2r_le_n : r + r ≤ n := by omega
  have hpad : 32 * 2 ^ r ≤ 2 ^ n := by
    have hr5 : r + 5 ≤ n := by omega
    have h1 : 32 * 2 ^ r = 2 ^ (r + 5) := by rw [pow_add]; ring
    rw [h1]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hr5
  have hcirc : 32 * 2 ^ r * (r + 1) ≤ (r + 1) * n ^ 3 := by
    have h32 : 32 * 2 ^ r ≤ n ^ 3 := by
      have h64 : 64 * M ≤ n ^ 3 := by
        dsimp only [M]
        nlinarith
      omega
    calc
      32 * 2 ^ r * (r + 1) = (r + 1) * (32 * 2 ^ r) := by ring
      _ ≤ (r + 1) * n ^ 3 := Nat.mul_le_mul_left (r + 1) h32
  exact ⟨n, r, hnN, by omega, h2r_le_n, hpad, by omega, hcirc⟩

end OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H4 :=
  OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H4.h4_main
