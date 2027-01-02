import OMAReductions.R_oeis_a096291_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- One witness m = 4955 > 4954 with a 4955 = a 4956 works for every n in the block.

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a096291_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _
  refine ⟨4955, by omega, by decide, ?_⟩
  decide +kernel
