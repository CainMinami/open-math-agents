import OMAStatements.S_oeis_a198015_c2
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a198015_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a198015_c2.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro f hf n
  have h := hf (n+14)
  change 1 * f (n+14) + (-2 * f (n+13) + (-1 * f (n+12) +
    (3 * f (n+11) + (0 * f (n+10) + (1 * f (n+9) +
    (-2 * f (n+8) + (-2 * f (n+7) + (1 * f (n+6) +
    (0 * f (n+5) + (3 * f (n+4) + (-1 * f (n+3) +
    (-2 * f (n+2) + (1 * f (n+1) + 0))))))))))))) = 0 at h
  linarith
