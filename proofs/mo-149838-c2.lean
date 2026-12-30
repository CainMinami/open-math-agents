import OMAStatements.S_mo_149838_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-149838-c2.lean (declaration OMA.S_mo_149838_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. The point (1, 1, 1, 1, 1): F = 5 - 5 = 0 and every partial derivative is 5 - 5 = 0.

theorem OMA.solution : type_of% @OMA.S_mo_149838_c2.main := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this <;> norm_num at this
  · simp [Fin.sum_univ_five] <;> norm_num
  · intro i
    simp
