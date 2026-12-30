import OMAStatements.S_mo_230636_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof. Block matrices: the block-diagonal matrix I ⊕ A ⊕ I has determinant det I · det A · det I
-- = det A = 1, and (I ⊕ A ⊕ I)ᵀ (I ⊕ form ⊕ (-I)) (I ⊕ A ⊕ I) = I ⊕ Aᵀ form A ⊕ (-I) = I ⊕ form ⊕ (-I)
-- blockwise, using Aᵀ form A = form. The identity-component hypothesis is not needed.

open OMA.S_mo_230636_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_230636_c2.main := by
  intro p q r s A _
  have hdet : A.val.det = 1 := A.2.1
  have hform : A.val.transpose * form p q * A.val = form p q := A.2.2
  simp only [extend, targetForm]
  constructor
  · rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, hdet]
    simp
  · simp [fromBlocks_transpose, fromBlocks_multiply, hform]
