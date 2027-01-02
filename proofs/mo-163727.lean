import OMAStatements.S_mo_163727
import Mathlib

/-!
Source: https://mathoverflow.net/questions/163727
Credit: @Captain-Hank-Murphy
-/

open OMA.S_mo_163727

namespace OMA.P_mo_163727

theorem det_transfer (E v : ℝ) : (transfer E v).det = 1 := by
  simp [transfer, Matrix.det_fin_two]

end OMA.P_mo_163727

open OMA.P_mo_163727 in
theorem OMA.solution : type_of% @OMA.S_mo_163727.main := by
  refine ⟨?_, det_transfer, ?_, ?_⟩
  · intro V E ψ h n
    ext i
    fin_cases i
    · simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith [h n]
    · simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro l
    induction l with
    | nil => simp
    | cons p l ih => simp [Matrix.det_mul, det_transfer, ih]
  · intro k n
    simp only [Solves]
    push_cast
    rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
    ring
