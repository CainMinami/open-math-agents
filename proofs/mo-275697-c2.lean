import OMAStatements.S_mo_275697_c2
import Mathlib

namespace Aux275697

open Matrix

lemma hadamard_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Y ⊙ (fun i j => x i * x j) = diagonal x * Y * diagonal x := by
  ext i j
  simp [Matrix.hadamard, mul_diagonal, diagonal_mul]
  ring

end Aux275697

open Matrix Aux275697 in
theorem OMA.solution : type_of% @OMA.S_mo_275697_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n Y x hY
    simp only
    rw [hadamard_eq]
    have hD : (diagonal x)ᴴ = diagonal x := by
      simp [conjTranspose, diagonal_transpose]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have := hY.posSemidef.conjTranspose_mul_mul_same (diagonal x)
      rwa [hD] at this
    · constructor
      · intro h i hi
        have := h.diag_pos (i := i)
        simp [mul_diagonal, diagonal_mul, hi] at this
      · intro hx
        have hinj : Function.Injective (diagonal x).mulVec := by
          intro v w hvw
          funext i
          have := congrFun hvw i
          simp only [mulVec_diagonal] at this
          exact mul_left_cancel₀ (hx i) this
        have := hY.conjTranspose_mul_mul_same hinj
        rwa [hD] at this
    · rw [det_mul, det_mul, det_diagonal]
      ring
  · refine ⟨1, !![0, 1; 1, 0], by simp, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.trace, Fin.sum_univ_two, Matrix.hadamard, Matrix.mul_apply, diagonal, Matrix.transpose_apply, vecHead, vecTail]
