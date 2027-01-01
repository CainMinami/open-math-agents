import OMAStatements.S_arxiv_1903_07042_c2
import Mathlib

namespace PH1903

open Matrix OMA.S_arxiv_1903_07042_c2

theorem exp_diag {n : ℕ} (v : Fin n → ℝ) :
    NormedSpace.exp (diagonal v) = diagonal (fun i => Real.exp (v i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem resp {n : ℕ} (a c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    impulseResponse (0 : Matrix (Fin n) (Fin n) ℝ) (diagonal a) 1 (fun i => Real.sqrt (c i)) t
      = ∑ i, c i * Real.exp (-(a i) * t) := by
  unfold impulseResponse
  have hM : t • ((0 - diagonal a) * (1 : Matrix (Fin n) (Fin n) ℝ)) =
      diagonal (fun i => -(a i) * t) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · simp [diagonal_apply_ne _ h]
  rw [hM, exp_diag, vecMul_one]
  unfold dotProduct
  simp only [mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Real.mul_self_sqrt (hc i)
  linear_combination (Real.exp (-(a i) * t)) * this

end PH1903

open PH1903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042_c2.main := by
  intro n a c ha hc
  refine ⟨⟨?_, ?_, ?_⟩, fun t => resp a c hc t⟩
  · simp [OMA.S_arxiv_1903_07042_c2.phModel]
  · simp only [OMA.S_arxiv_1903_07042_c2.phModel]
    exact Matrix.PosSemidef.diagonal (fun i => ha i)
  · exact Matrix.PosDef.one
