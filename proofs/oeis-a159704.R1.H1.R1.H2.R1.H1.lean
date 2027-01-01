import OMAReductions.R_oeis_a159704_R1_H1_R1_H2_R1

-- Step oeis-a159704.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a159704.R1.H1.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ m : ℕ, 6071 < m → m ≤ 6221 → m % 3 = 1 → 3 ≤ (2 * m) % 5 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem OMA.solution : OMA.R_oeis_a159704_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a159704_R1_H1_R1_H2_R1.H1_holds

