import OMAReductions.R_arxiv_2007_08565_R1_H3_R1
import Mathlib

open Polynomial OMA.S_arxiv_2007_08565

theorem OMA.solution : OMA.R_arxiv_2007_08565_R1_H3_R1.H1 := by
  dsimp only [OMA.R_arxiv_2007_08565_R1_H3_R1.H1]
  have hpoly :
      (let u := ratioCounts (.parallel .edge .edge)
       let v := ratioCounts (.parallel .edge .edge)
       u.pole * finiteRatioCount v + finiteRatioCount u * v.pole +
         (X + 1) * (u.zeroRatio * v.nonzeroRatio + u.nonzeroRatio * v.zeroRatio +
           X * u.nonzeroRatio * v.nonzeroRatio)) =
      (X ^ 4 + C 7 * X ^ 3 + C 16 * X ^ 2 + C 14 * X + C 4 : ℕ[X]) := by
    simp only [ratioCounts, reverseRatio, seriesCounts, finiteRatioCount, map_ofNat]
    ring
  rw [hpoly]
  set p : ℕ[X] := X ^ 4 + C 7 * X ^ 3 + C 16 * X ^ 2 + C 14 * X + C 4
  have hp_form : p = X ^ 4 + C (7 : ℕ) * X ^ 3 + C (16 : ℕ) * X ^ 2 + C (14 : ℕ) * X ^ 1 + C (4 : ℕ) := by
    simp [p]
  have hc0 : p.coeff 0 = 4 := by
    rw [hp_form]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hc1 : p.coeff 1 = 14 := by
    rw [hp_form]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hc2 : p.coeff 2 = 16 := by
    rw [hp_form]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hc3 : p.coeff 3 = 7 := by
    rw [hp_form]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hc4 : p.coeff 4 = 1 := by
    rw [hp_form]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hc_ge : ∀ k : ℕ, 5 ≤ k → p.coeff k = 0 := by
    intro k hk
    have h4 : k ≠ 4 := by omega
    have h3 : k ≠ 3 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : k ≠ 1 := by omega
    have h0 : k ≠ 0 := by omega
    rw [hp_form]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, h4, h3, h2, h1, h0, if_false, mul_zero, add_zero]
  intro i hi _
  by_cases hle : i ≤ 3
  · interval_cases i <;> norm_num [hc0, hc1, hc2, hc3, hc4]
  · rw [hc_ge (i + 1) (by omega), mul_zero]
    exact Nat.zero_le _
