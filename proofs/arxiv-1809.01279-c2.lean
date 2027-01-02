import OMAStatements.S_arxiv_1809_01279_c2
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279_c2.main := by
  intro y z T t hW hy hT
  have hD : y * derivative (derivative z) - derivative (derivative y) * z = derivative T := by
    rw [← hW, derivative_sub, derivative_mul, derivative_mul]
    ring
  have e1 := congrArg (Polynomial.eval t) hW
  have e2 := congrArg (Polynomial.eval t) hD
  simp only [eval_sub, eval_mul, hy, zero_mul] at e1 e2
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0] at e1
    apply hT
    rw [← e1]
    ring
  · rw [← e1, ← e2]
    ring
