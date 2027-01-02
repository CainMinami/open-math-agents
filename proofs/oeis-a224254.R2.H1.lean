import OMAReductions.R_oeis_a224254_R2
import Mathlib

-- Credit: @jmillertasirio
/- Verify the first positive return time for each of the five starting points. -/

theorem OMA.solution : OMA.R_oeis_a224254_R2.H1 := by
  refine ⟨⟨0, ?_, ?_⟩, ⟨-1, ?_, ?_⟩, ⟨1, ?_, ?_⟩, ⟨-5, ?_, ?_⟩, ⟨-17, ?_, ?_⟩⟩
  all_goals first
    | decide +kernel
    | intro k lo hi; interval_cases k <;> decide +kernel
