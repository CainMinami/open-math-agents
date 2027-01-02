import OMAReductions.R_oeis_a395412_R1_H1_R1

-- Step oeis-a395412.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a395412.R1.H1.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_oeis_a395412_R1_H1_R1.H1 := by
  intro n hn h1
  subst h1
  change OMA.S_oeis_a395412.a 1 ≠ 0
  unfold OMA.S_oeis_a395412.a
  apply Finset.card_ne_zero.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  have hpr : OMA.S_oeis_a395412.pr 1 = 2 := by
    simp [OMA.S_oeis_a395412.pr, Nat.nth_prime_zero_eq_two]
  have hp : OMA.S_oeis_a395412.primorial' 1 = 2 := by
    simp [OMA.S_oeis_a395412.primorial', Nat.nth_prime_zero_eq_two]
  refine ⟨?_, squarefree_one, ?_⟩
  · rw [hpr]; decide
  · rw [hp]; decide
