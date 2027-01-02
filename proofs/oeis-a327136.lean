import OMAStatements.S_oeis_a327136
import Mathlib

-- Shorter disproof of OEIS A327136: at n = 0 the bounds force 1 < term 0 < 2. This version: @tylerpixel

open OMA.S_oeis_a327136 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327136.main) := by
  intro h
  rcases h 0, h 1 with ⟨⟨a, b⟩, c, d⟩
  suffices 2 * term 0 + 1 < term 1 ∧ term 1 < 2 * term 0 + 2 by omega
  rify
  constructor <;> linarith
