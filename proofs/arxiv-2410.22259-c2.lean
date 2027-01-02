import OMAStatements.S_arxiv_2410_22259_c2
import Mathlib

namespace W04d

open OMA.S_arxiv_2410_22259_c2

/-- The matrix AB. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := !![13, 18; 18, 25]

/-- Positive powers of AB have all entries positive and top-left entry at least 13. -/
lemma pow_bound (n : ℕ) :
    13 ≤ (M ^ (n + 1)) 0 0 ∧ 0 < (M ^ (n + 1)) 0 1 ∧
    0 < (M ^ (n + 1)) 1 0 ∧ 0 < (M ^ (n + 1)) 1 1 := by
  induction n with
  | zero => simp [M]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [pow_succ]
    generalize M ^ (k + 1) = P at *
    simp only [Matrix.mul_apply, Fin.sum_univ_two, M, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma no_minus_two (a b : ℤ) : 6 * a ^ 2 + 4 * a * b - 6 * b ^ 2 ≠ -2 := by
  intro h
  have h5 : ((6 * a ^ 2 + 4 * a * b - 6 * b ^ 2 : ℤ) : ZMod 5) = ((-2 : ℤ) : ZMod 5) := by
    rw [h]
  push_cast at h5
  have key : ∀ x y : ZMod 5, 6 * x ^ 2 + 4 * x * y - 6 * y ^ 2 ≠ -2 := by decide
  exact key _ _ h5

end W04d

open OMA.S_arxiv_2410_22259_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259_c2.main := by
  have hAB : A * B = !![13, 18; 18, 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  refine ⟨?_, ?_, ?_, ?_, hAB, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [q, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons]
    ring
  · intro v
    simp only [q, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro n hn h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := (W04d.pow_bound k).1
    rw [hAB] at h
    change (W04d.M ^ (k + 1)) = 1 at h
    rw [h] at hb
    simp at hb
  · intro v
    exact W04d.no_minus_two (v 0) (v 1)
  · ext i; fin_cases i <;> simp [B]
  · simp [q]
