import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @julianibarz (early_zeros, restart_value, unit_run, positive_step and prime_run)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72063439923c4ee81c3b4d775ffff94db0f7865e/reductions/OeisA261307.conjecture.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72063439923c4ee81c3b4d775ffff94db0f7865e/reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Credit: The Formal Conjectures Authors (statement and sequence)
-- Source: https://oeis.org/A261307

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

-- The prime potential 6299 forces a countdown through the required interval.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro m q S k lo hi _ hz
  exfalso
  have h : a 119 = 780 := by decide +kernel
  have r := prime_run 119 (m - 119) (by decide) (by omega) (by rw [h]; norm_num)
  rw [show 119 + (m - 119) = m by omega, hz, h] at r
  omega
