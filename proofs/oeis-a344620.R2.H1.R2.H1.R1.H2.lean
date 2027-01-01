import OMAReductions.R_oeis_a344620_R2_H1_R2_H1_R1

-- Credit: @charlesbreeze
-- Credit: @thatoneguy006 for the reduction, candidate triples and sign table.
-- Credit: Zhi-Wei Sun for A344620 and @coleman415 for its Lean statement.
-- Source: https://oeis.org/A344620
-- The two fixed signs leave 9 independent Booleans. The kernel
-- computes the table entry or a successful triple on all 512 assignments.

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a344620_R2_H1_R2_H1_R1.H2 := by
  intro t h1 h3
  rw [h1, h3]
  generalize t 2 = b2, t 5 = b5, t 7 = b7, t 11 = b11, t 13 = b13, t 19 = b19, t 31 = b31, t 37 = b37, t 41 = b41
  revert b2 b5 b7 b11 b13 b19 b31 b37 b41
  decide +kernel
