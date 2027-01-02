import OMAStatements.S_oeis_a187169
import Mathlib

open OMA.S_oeis_a187169

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187169.main := by
  have h : shapes.all fun w => w.2 ≤ 7 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag, numerator]
  -- Above the boundary each summand is polynomial in the side length.
  all_goals
    unfold S_oeis_a187169.sequence
    generalize shapes = L at *
    induction L <;> simp [Prod.le_def] at *
    rename_i ih
    simp (disch := omega) [placed]
    linarith [ih h.2]
