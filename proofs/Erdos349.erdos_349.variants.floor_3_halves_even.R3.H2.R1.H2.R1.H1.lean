import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1_H2_R1

-- Problem: Erdos349.erdos_349.variants.floor_3_halves_even.R3.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @1-13rm0d for the orbit criterion, @walterreade for the split in receipt 160166.
-- Source: https://www.erdosproblems.com/349
-- The earlier interval used n = 305 and k = 1 (@TurtlesMaster1, via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b0ff07695ef120fc366fb7b43c098e426f1f578/proofs/Erdos349.erdos_349.variants.floor_3_halves_even.R3.H2.R1.H1.lean
-- At n = 608 the starting integer itself is 1 modulo 4.

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1_H2_R1.H1 := by
  intro N _ hN
  refine ⟨608, by omega, 0, ?_⟩
  decide +kernel
