import OMAStatements.S_mo_172837
import Mathlib

open OMA.S_mo_172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  have hM : (perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2] =
      !![a + b + d₂, -b; -b, b + d₃] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hM, Matrix.det_fin_two]
  norm_num
  ring
