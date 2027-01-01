import OMAReductions.R_oeis_a253647_R1_H2_R1_H1_R1

-- Step oeis-a253647.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a253647.R1.H2.R1.H1.R1
-- Credit: @Stewasev
-- H2 := ∀ r : ℕ, 300 < r → r < 100 → r % 2 = 0 → r % 4 = 0 → ¬ 5 ∣ r →     (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →     Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →       0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem OMA.solution : OMA.R_oeis_a253647_R1_H2_R1_H1_R1.H2 := by
  intro r h1 h2
  omega

