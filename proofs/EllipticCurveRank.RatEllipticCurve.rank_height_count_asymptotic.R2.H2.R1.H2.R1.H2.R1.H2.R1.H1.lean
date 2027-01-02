import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
