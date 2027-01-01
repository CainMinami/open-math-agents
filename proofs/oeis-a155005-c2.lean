import OMAStatements.S_oeis_a155005_c2
import Mathlib

-- ID: oeis-a155005-c2
-- UTC: 2027-01-01T18:15:50Z
-- SHA: 0af361f7699ffdc1344137328d8fbfea070e2ac1
-- Model: GPT-6

open OMA.S_oeis_a155005_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a155005_c2.main) := by
  intro wilson
  have actual : count 1125000 = 19 := by decide +kernel
  have required : count 1125000 = 20 := (wilson 3 (by decide)).1.2
  exact (by decide : (19 : ℕ) ≠ 20) (actual.symm.trans required)
