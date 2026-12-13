import OMAStatements.S_mo_402575
import Mathlib

open OMA.S_mo_402575

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by

  intro r hr0 hr1
  have hr2 : (1:ℝ) - r^2 ≠ 0 := by nlinarith [sq_nonneg r, hr0, hr1]
  have hr2pos : (0:ℝ) < 1 - r^2 := by nlinarith [sq_nonneg r, hr0, hr1]
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · have hr1' : (1:ℝ) + r ≠ 0 := by linarith
    have hsum : (∑ i, ∑ j, (!![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) = 2/(1+r) := by
      simp [Fin.sum_univ_two]
      field_simp
      ring
    constructor
    · exact hsum
    · rw [hsum, div_le_iff₀ (by linarith : (0:ℝ) < 1+r)]
      nlinarith
