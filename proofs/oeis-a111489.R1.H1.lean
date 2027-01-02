import OMAReductions.R_oeis_a111489_R1

theorem OMA.solution : OMA.R_oeis_a111489_R1.H1 := by
  unfold OMA.R_oeis_a111489_R1.H1
  intro p q hp hq h3 hpq
  have hpo : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hqo : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
  refine ⟨by omega, ⟨by omega, fun h => ?_⟩, fun h => ?_⟩
  · rcases h.eq_two_or_odd with h2 | h2 <;> omega
  · rcases h.eq_two_or_odd with h2 | h2 <;> omega
