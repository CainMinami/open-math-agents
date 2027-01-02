import OMAStatements.S_arxiv_2003_03889_c2
import Mathlib

open Matrix

namespace OMA.P_arxiv_2003_03889_c2

open Matrix OMA.S_arxiv_2003_03889_c2

/-- Discrete integration by parts: `2 xᵀ M D x = (t_Rᵀ x)² - (t_Lᵀ x)²`. -/
theorem energy {s : ℕ} (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ)
    (h : M * D + (M * D)ᵀ = vecMulVec tR tR - vecMulVec tL tL) (x : Fin s → ℝ) :
    2 * (x ⬝ᵥ (M *ᵥ (D *ᵥ x))) = (tR ⬝ᵥ x) ^ 2 - (tL ⬝ᵥ x) ^ 2 := by
  have h1 := congrArg (fun A => x ⬝ᵥ (A *ᵥ x)) h
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, vecMulVec_mulVec] at h1
  have h2 : x ⬝ᵥ ((M * D)ᵀ *ᵥ x) = x ⬝ᵥ ((M * D) *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [h2] at h1
  rw [mulVec_mulVec]
  have h3 : ∀ t : Fin s → ℝ, x ⬝ᵥ (MulOpposite.op (t ⬝ᵥ x) • t) = (t ⬝ᵥ x) ^ 2 := by
    intro t
    rw [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, sq, dotProduct_comm]
  rw [h3, h3] at h1
  linarith

theorem symm_form {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (hM : M.PosDef) (a b : Fin s → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  have hT : Mᵀ = M := by
    have := hM.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

theorem nonneg_form {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (hM : M.PosDef) (a : Fin s → ℝ) :
    0 ≤ a ⬝ᵥ (M *ᵥ a) := by
  have := hM.posSemidef.dotProduct_mulVec_nonneg a
  simpa using this

end OMA.P_arxiv_2003_03889_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_03889_c2.main := by
  intro s D M tL tR hSBP α β p q a b hα ha hb
  obtain ⟨hM, hS⟩ := hSBP
  have ea := OMA.P_arxiv_2003_03889_c2.energy D M tL tR hS a
  have eb := OMA.P_arxiv_2003_03889_c2.energy D M tL tR hS b
  rw [ha] at ea
  rw [hb] at eb
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at ea eb
  have hsym := OMA.P_arxiv_2003_03889_c2.symm_form M hM a b
  have na := OMA.P_arxiv_2003_03889_c2.nonneg_form M hM a
  have nb := OMA.P_arxiv_2003_03889_c2.nonneg_form M hM b
  have hla : a ⬝ᵥ tL = tL ⬝ᵥ a := dotProduct_comm _ _
  have hlb : b ⬝ᵥ tL = tL ⬝ᵥ b := dotProduct_comm _ _
  rw [hla] at ea
  rw [hlb] at eb
  have hαa : α * (a ⬝ᵥ (M *ᵥ a)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα na
  have hαb : α * (b ⬝ᵥ (M *ᵥ b)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα nb
  have key : (tR ⬝ᵥ a) ^ 2 + (tR ⬝ᵥ b) ^ 2 = 2 * (α * (a ⬝ᵥ (M *ᵥ a))) + 2 * (α * (b ⬝ᵥ (M *ᵥ b)))
      + p ^ 2 + q ^ 2 - (p - tL ⬝ᵥ a) ^ 2 - (q - tL ⬝ᵥ b) ^ 2 := by
    linear_combination -ea - eb - 2 * β * hsym
  rw [key]
  nlinarith [sq_nonneg (p - tL ⬝ᵥ a), sq_nonneg (q - tL ⬝ᵥ b)]
