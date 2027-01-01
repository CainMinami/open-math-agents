import OMAStatements.S_mo_437164_c2
import Mathlib

open OMA.S_mo_437164_c2

namespace X3_437164

theorem detEq (ε : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) (h : Diagonalizes (M ε) P) :
    P.det = 0 ∨ P.det = ε * P 0 0 * P 0 1 ∨ P.det = -(ε * P 0 0 * P 0 1) := by
  obtain ⟨d, hd⟩ := h
  have e00 := congrFun (congrFun hd 0) 0
  have e01 := congrFun (congrFun hd 0) 1
  have e10 := congrFun (congrFun hd 1) 0
  have e11 := congrFun (congrFun hd 1) 1
  simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at e00 e01 e10 e11
  rw [Matrix.det_fin_two]
  have a : P 1 0 = 0 ∨ d 0 = ε := by
    rcases mul_eq_zero.mp (show P 1 0 * (ε - d 0) = 0 by linear_combination e10) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  have b : P 1 1 = 0 ∨ d 1 = ε := by
    rcases mul_eq_zero.mp (show P 1 1 * (ε - d 1) = 0 by linear_combination e11) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  rcases a with a | a <;> rcases b with b | b
  · left; rw [a, b]; ring
  · right; left; rw [a, e01, b]; ring
  · right; right; rw [b, e00, a]; ring
  · left; rw [e00, e01, a, b]; ring

end X3_437164

theorem OMA.solution : type_of% @OMA.S_mo_437164_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε P h
    rcases X3_437164.detEq ε P h with h | h | h <;> rw [h]
    · rw [norm_zero]; positivity
    · simp
    · simp
  · rintro ⟨P, hP, h⟩
    rcases X3_437164.detEq 0 P h with h' | h' | h' <;>
      · rw [h'] at hP; simp at hP
  · intro ε hε
    refine ⟨?_, ![0, ε], ?_⟩
    · rw [Matrix.det_fin_two_of]; simpa using hε
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
