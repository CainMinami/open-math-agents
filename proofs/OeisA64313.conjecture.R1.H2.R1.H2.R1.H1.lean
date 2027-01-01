import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1_H2_R1
import Mathlib

private abbrev piL : ℕ := 314159265
private abbrev piU : ℕ := 314159266
private abbrev piD : ℕ := 100000000

private def kMax (n : ℕ) : ℕ :=
  (3 * piD * piD * n * n - piL * piL) / (12 * piL * piD)

private def checkBound (n : ℕ) : Bool :=
  decide (1000 * n * n * (12 * piU * piD * kMax n + piU * piU) + 2172 * piU * piD ≤
    3000 * piD * piD * n ^ 4)

private lemma all_checkBound : ∀ n ∈ List.range 301, 5 ≤ n → checkBound n = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n k hn_le hn_ge hhyp
  have hpiL : (piL : ℝ) / (piD : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num [piL, piD] at h ⊢
    linarith
  have hpiU : Real.pi < (piU : ℝ) / (piD : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num [piU, piD] at h ⊢
    linarith
  have hD_pos : (0 : ℝ) < (piD : ℝ) := by norm_num [piD]
  have hL_nonneg : (0 : ℝ) ≤ (piL : ℝ) / (piD : ℝ) := by norm_num [piL, piD]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlow_real :
      12 * ((piL : ℝ) / (piD : ℝ)) * (k : ℝ) + ((piL : ℝ) / (piD : ℝ)) ^ 2 ≤
        3 * (n : ℝ) ^ 2 := by
    nlinarith [Real.pi_pos]
  have hlow_mul :
      12 * (piL : ℝ) * (piD : ℝ) * (k : ℝ) + (piL : ℝ) * (piL : ℝ) ≤
        3 * (piD : ℝ) * (piD : ℝ) * (n : ℝ) * (n : ℝ) := by
    have hD2 : (0 : ℝ) < (piD : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlow_real hD2.le
    have h2 :
        (12 * ((piL : ℝ) / (piD : ℝ)) * (k : ℝ) + ((piL : ℝ) / (piD : ℝ)) ^ 2) * (piD : ℝ) ^ 2 =
          12 * (piL : ℝ) * (piD : ℝ) * (k : ℝ) + (piL : ℝ) * (piL : ℝ) := by
      field_simp [hD_pos.ne']
    have h3 : 3 * (n : ℝ) ^ 2 * (piD : ℝ) ^ 2 =
        3 * (piD : ℝ) * (piD : ℝ) * (n : ℝ) * (n : ℝ) := by ring
    rw [← h2, ← h3]
    exact h1
  have hlow_nat : 12 * piL * piD * k + piL * piL ≤ 3 * piD * piD * n * n := by
    exact_mod_cast hlow_mul
  have hk_le : k ≤ kMax n := by
    unfold kMax
    rw [Nat.le_div_iff_mul_le (by norm_num [piL, piD]), Nat.mul_comm]
    omega
  have hmem : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hchk := all_checkBound n hmem hn_ge
  unfold checkBound at hchk
  rw [decide_eq_true_eq] at hchk
  have hchk_real :
      1000 * (n : ℝ) * (n : ℝ) * (12 * (piU : ℝ) * (piD : ℝ) * (kMax n : ℝ) + (piU : ℝ) * (piU : ℝ)) +
        2172 * (piU : ℝ) * (piD : ℝ) ≤
        3000 * (piD : ℝ) * (piD : ℝ) * (n : ℝ) ^ 4 := by
    exact_mod_cast hchk
  have hk_real : (k : ℝ) ≤ (kMax n : ℝ) := Nat.cast_le.mpr hk_le
  have hU_pos : (0 : ℝ) < (piU : ℝ) / (piD : ℝ) := by norm_num [piU, piD]
  have hquad_le :
      12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤
        12 * ((piU : ℝ) / (piD : ℝ)) * (kMax n : ℝ) + ((piU : ℝ) / (piD : ℝ)) ^ 2 := by
    nlinarith [Real.pi_pos]
  have hn2_nonneg : (0 : ℝ) ≤ 1000 * (n : ℝ) ^ 2 := by positivity
  have hstep :
      1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
        1000 * (n : ℝ) ^ 2 *
          (12 * ((piU : ℝ) / (piD : ℝ)) * (kMax n : ℝ) + ((piU : ℝ) / (piD : ℝ)) ^ 2) +
          2172 * ((piU : ℝ) / (piD : ℝ)) := by
    nlinarith
  have htop :
      1000 * (n : ℝ) ^ 2 *
          (12 * ((piU : ℝ) / (piD : ℝ)) * (kMax n : ℝ) + ((piU : ℝ) / (piD : ℝ)) ^ 2) +
          2172 * ((piU : ℝ) / (piD : ℝ)) ≤
        3000 * (n : ℝ) ^ 4 := by
    have hD2 : (0 : ℝ) < (piD : ℝ) ^ 2 := by positivity
    have hmul :
        (1000 * (n : ℝ) ^ 2 *
            (12 * ((piU : ℝ) / (piD : ℝ)) * (kMax n : ℝ) + ((piU : ℝ) / (piD : ℝ)) ^ 2) +
            2172 * ((piU : ℝ) / (piD : ℝ))) * (piD : ℝ) ^ 2 ≤
          (3000 * (n : ℝ) ^ 4) * (piD : ℝ) ^ 2 := by
      have hL :
          (1000 * (n : ℝ) ^ 2 *
              (12 * ((piU : ℝ) / (piD : ℝ)) * (kMax n : ℝ) + ((piU : ℝ) / (piD : ℝ)) ^ 2) +
              2172 * ((piU : ℝ) / (piD : ℝ))) * (piD : ℝ) ^ 2 =
            1000 * (n : ℝ) * (n : ℝ) *
              (12 * (piU : ℝ) * (piD : ℝ) * (kMax n : ℝ) + (piU : ℝ) * (piU : ℝ)) +
              2172 * (piU : ℝ) * (piD : ℝ) := by
        field_simp [hD_pos.ne']
      have hR : (3000 * (n : ℝ) ^ 4) * (piD : ℝ) ^ 2 =
          3000 * (piD : ℝ) * (piD : ℝ) * (n : ℝ) ^ 4 := by ring
      rw [hL, hR]
      exact hchk_real
    nlinarith
  linarith
