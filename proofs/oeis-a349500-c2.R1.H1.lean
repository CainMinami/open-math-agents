import OMAReductions.R_oeis_a349500_c2_R1

-- Credit: @charlesbreeze, using the earlier local draft with Gemini Neon.
-- Credit: @trnorga for the corrected statement.
-- Source: https://oeis.org/A349500
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401027
-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/403520

-- The divisor sum divides both 2p and 2(p+1), hence divides 2.
theorem OMA.solution : OMA.R_oeis_a349500_c2_R1.H1 := by
  intro p hp hh
  have hd := hh.2
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Finset.card_pair hp.ne_one.symm] at hd
  have htwo : 1 + p ∣ 2 := (Nat.dvd_add_right hd).mp ⟨2, by omega⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 2) htwo
  have := hp.two_le
  omega
