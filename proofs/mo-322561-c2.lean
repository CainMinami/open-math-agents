import OMAStatements.S_mo_322561_c2
import Mathlib

namespace Fermat322561

open OMA.S_mo_322561_c2

lemma cyc_mulVec (v : Fin 4 → ℂ) (i : Fin 4) : (cyc.mulVec v) i = v (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, cyc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (i + 1)]
  simp

lemma cyc_sq_apply : (cyc ^ 2) 0 2 = 1 := by
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  simp [cyc]

end Fermat322561

open OMA.S_mo_322561_c2 Fermat322561 in
theorem OMA.solution : type_of% @OMA.S_mo_322561_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyc, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · intro c h
    have h1 := congrFun (congrFun h 0) 2
    rw [cyc_sq_apply] at h1
    simp at h1
  · intro v hv
    simp only [cyc_mulVec, Fin.sum_univ_four] at hv ⊢
    have e1 : (0 : Fin 4) + 1 = 1 := rfl
    have e2 : (1 : Fin 4) + 1 = 2 := rfl
    have e3 : (2 : Fin 4) + 1 = 3 := rfl
    have e4 : (3 : Fin 4) + 1 = 0 := rfl
    rw [e1, e2, e3, e4]
    linear_combination hv
  · intro v hv0 hv μ hμ
    have h : ∀ i, v (i + 1) = μ * v i := by
      intro i
      have := congrFun hμ i
      rw [cyc_mulVec] at this
      simpa using this
    have h1 : v 1 = μ * v 0 := h 0
    have h2 : v 2 = μ * v 1 := h 1
    have h3 : v 3 = μ * v 2 := h 2
    have h4 : v 0 = μ * v 3 := h 3
    have hμ4 : v 0 = μ ^ 4 * v 0 := by
      linear_combination h4 + μ * h3 + μ ^ 2 * h2 + μ ^ 3 * h1
    have hv00 : v 0 ≠ 0 := by
      intro h0
      apply hv0
      funext i
      fin_cases i
      · exact h0
      · simp [h1, h0]
      · simp [h2, h1, h0]
      · simp [h3, h2, h1, h0]
    have hm : μ ^ 4 = 1 := by
      have : (μ ^ 4 - 1) * v 0 = 0 := by linear_combination -hμ4
      rcases mul_eq_zero.mp this with h' | h'
      · linear_combination h'
      · exact absurd h' hv00
    rw [Fin.sum_univ_four, h3, h2, h1] at hv
    have : 4 * v 0 ^ 4 = 0 := by
      linear_combination hv - (v 0 ^ 4 * (μ ^ 8 + 2 * μ ^ 4 + 3)) * hm
    have : v 0 ^ 4 = 0 := by
      have h4' : (4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp this).resolve_left h4'
    exact hv00 (pow_eq_zero_iff (by norm_num) |>.mp this)
