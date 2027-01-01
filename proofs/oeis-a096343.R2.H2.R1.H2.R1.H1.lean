import OMAReductions.R_oeis_a096343_R2_H2_R1_H2_R1

-- Problem: oeis-a096343.R2.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @gblacher2, @thread3d and @walterreade for the statement and splits.
-- Credit: @vavo for the kernel-check approach in the previous interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a096343.R2.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://oeis.org/A096343 (Jason Earls)

-- The two digit products at 757 and 758 each have 1273 binary ones.
-- This one equality supplies a successor simultaneously for the whole interval.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_oeis_a096343_R2_H2_R1_H2_R1.H1 := by
  intro n _ hu _
  refine ⟨757, by omega, by decide, ?_⟩
  decide +kernel
