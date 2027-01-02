import OMAReductions.R_oeis_a020665_R1_H3_R2_H2_R1

-- Source: https://oeis.org/A020665
-- Credit: @walterreade (small-base split, https://lefttosolve.com/r/171241)
-- Credit: @Value-DD and @dchaplinsky (parent reductions)
-- The only odd multiple of five in the interval is 5, whose square is 9 modulo 16.
theorem OMA.solution : OMA.R_oeis_a020665_R1_H3_R2_H2_R1.H1 := by
  intro b lo hi ho hf _ _ m hm _ hpow
  have hb : b = 5 := by omega
  have hbad : ¬ b ^ 2 ≡ 1 [MOD 2 ^ 4] := by rw [hb]; decide
  exact (hbad (hpow.of_dvd (pow_dvd_pow 2 hm))).elim
