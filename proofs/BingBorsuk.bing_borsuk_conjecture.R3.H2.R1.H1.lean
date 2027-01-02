import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R3_H2_R1

-- Step BingBorsuk.bing_borsuk_conjecture.R3.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R3_H2_R1.H1 := by
  intro v0 v1 v2 v3 v4 v5
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  try clear v2
  try clear v3
  try clear v4
  try clear v5
  omega
