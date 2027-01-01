import OMAReductions.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1

-- Step OeisA229969.conjecture_1.R1.H2.R3.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1.H2 := by
  classical
  intro A f hf
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : (f a).minFac ^ 3 ≤ f a
  · left
    refine ⟨ha, (f a).minFac, ?_, h⟩
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by have := hf a ha; omega), Nat.minFac_dvd _, by have := hf a ha; omega⟩
  · right
    exact ⟨ha, by omega⟩
