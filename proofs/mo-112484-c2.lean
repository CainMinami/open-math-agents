import OMAStatements.S_mo_112484_c2
import Mathlib

namespace X5_112484
open OMA.S_mo_112484_c2 Polynomial Matrix

lemma cpA (k : ℤ) : (matA k).charpoly = X ^ 2 + C (4 * k + 3) := by
  rw [charpoly_fin_two, matA, trace_fin_two_of, det_fin_two_of]
  simp

lemma cpB (k : ℤ) : (matB k).charpoly = X ^ 2 + C (4 * k + 3) := by
  rw [charpoly_fin_two, matB, trace_fin_two_of, det_fin_two_of]
  simp only [add_neg_cancel, map_zero, zero_mul, sub_zero]
  congr 2; ring

lemma simQ (k : ℤ) (hk : 0 ≤ k) : ∃ V : Matrix (Fin 2) (Fin 2) ℚ, V.det ≠ 0 ∧
    V * (matA k).map (Int.cast : ℤ → ℚ) = (matB k).map (Int.cast : ℤ → ℚ) * V := by
  refine ⟨!![1, 1; 0, 2 * (k : ℚ) + 2], ?_, ?_⟩
  · rw [det_fin_two_of]
    have : (0 : ℚ) ≤ k := by exact_mod_cast hk
    intro h; linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, matB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma notZ (k : ℤ) : ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ U * matA k = matB k * U := by
  rintro ⟨U, hU, h⟩
  have e : ∀ i j, (U * matA k) i j = (matB k * U) i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e10 := e 1 0
  simp [matA, matB, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  rw [det_fin_two] at hU
  have hd : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 2 * ((k + 1) * U 0 0 ^ 2 - U 0 0 * U 1 0 + U 1 0 ^ 2) := by
    rw [e00, e10]; ring
  rw [hd] at hU
  rcases Int.isUnit_iff.1 hU with h1 | h1 <;> omega

end X5_112484

theorem OMA.solution : type_of% @OMA.S_mo_112484_c2.main :=
  fun k hk => ⟨X5_112484.cpA k, X5_112484.cpB k, X5_112484.simQ k hk, X5_112484.notZ k⟩
