import OMAReductions.R_oeis_a342348_R1_H1_R1_H2_R1

-- Even values from 11002 through 22000. In some base from 5 through 10 a digit exceeds 3.

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a342348_R1_H1_R1_H2_R1.H1 := by
  have key : ∀ i < 10999, (11002 + i) % 2 = 0 →
      ∃ j < 6, ∃ k < 7, 3 < ((11002 + i) / (j + 5) ^ k) % (j + 5) := by
    decide +kernel
  intro m hlo hhi heven hall
  have hge : 11002 ≤ m := by omega
  obtain ⟨j, hj, k, -, hk⟩ := key (m - 11002) (by omega) (by
    rw [show 11002 + (m - 11002) = m by omega]; exact heven)
  rw [show 11002 + (m - 11002) = m by omega] at hk
  have := hall (j + 5) (by omega) (by omega) k
  omega
