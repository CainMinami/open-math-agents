import OMAStatements.S_arxiv_2003_08703_c2
import Mathlib

namespace W03a

open OMA.S_arxiv_2003_08703_c2

lemma quad (τ : ℝ) (h : τ ^ 2 = τ + 1) (x : Fin 4 → ℝ) :
    dotProduct x ((gram τ).mulVec x) =
      2 * (x 0 + (τ * x 2 + (1 - τ) * x 3) / 2) ^ 2 +
      2 * (x 1 + ((τ - 1) * x 2 + τ * x 3) / 2) ^ 2 + (x 2 ^ 2 + x 3 ^ 2) / 2 := by
  simp only [dotProduct, Matrix.mulVec, gram, Fin.sum_univ_four]
  simp
  linear_combination (-(x 2 ^ 2 + x 3 ^ 2)) * h

lemma pos (τ : ℝ) (h : τ ^ 2 = τ + 1) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < dotProduct x ((gram τ).mulVec x) := by
  rw [quad τ h]
  by_contra hc
  push Not at hc
  have h1 := sq_nonneg (x 0 + (τ * x 2 + (1 - τ) * x 3) / 2)
  have h2 := sq_nonneg (x 1 + ((τ - 1) * x 2 + τ * x 3) / 2)
  have h3 := sq_nonneg (x 2)
  have h4 := sq_nonneg (x 3)
  have e2 : x 2 = 0 := by nlinarith
  have e3 : x 3 = 0 := by nlinarith
  have e0 : x 0 = 0 := by
    rw [e2, e3] at h1 hc; nlinarith
  have e1 : x 1 = 0 := by
    rw [e2, e3] at h2 hc; nlinarith
  apply hx
  funext i
  fin_cases i <;> simp [e0, e1, e2, e3]

lemma quad12 (τ : ℝ) (x : Fin 4 × Fin 3 → ℝ) :
    dotProduct x ((gram12 τ).mulVec x) = ∑ k : Fin 3,
      dotProduct (fun i => x (i, k)) ((gram τ).mulVec fun i => x (i, k)) := by
  simp only [dotProduct, Matrix.mulVec, gram12, Matrix.blockDiagonal_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hb]
  · simp

end W03a

open OMA.S_arxiv_2003_08703_c2 W03a in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703_c2.main := by
  intro τ h
  have hdet : (gram τ).det = 1 := by
    unfold gram
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    linear_combination (4 * τ ^ 2 - 4 * τ - 8) * h
  refine ⟨?_, ?_, hdet, pos τ h, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gram]
  · intro i
    fin_cases i <;> simp [gram]
  · simp [gram12, Matrix.det_blockDiagonal, hdet]
  · intro x hx
    rw [quad12]
    have hnn : ∀ k : Fin 3, 0 ≤ dotProduct (fun i => x (i, k)) ((gram τ).mulVec fun i => x (i, k)) := by
      intro k
      by_cases hk : (fun i => x (i, k)) = 0
      · rw [hk]; simp
      · exact (pos τ h _ hk).le
    obtain ⟨⟨i, k⟩, hik⟩ : ∃ p, x p ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    have hk : (fun i => x (i, k)) ≠ 0 := fun h0 => hik (congrFun h0 i)
    exact lt_of_lt_of_le (pos τ h _ hk)
      (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k))
