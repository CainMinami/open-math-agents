import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA1157.conjecture.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA1157.conjecture.R2.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @romanturtle3126
-- H2 := ∀ r n m : ℕ, 300 < r → r ≤ 300 → r.Prime → 0 < n → 0 < m → n ≠ m →     n.primeFactors = m.primeFactors →     3 ≤ n.primeFactors.card →     2 ∣ n → 2 ∣ m →     n.factorization 2 ≠ m.factorization 2 →     (∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p) →     (∃ p ∈ n.primeFactors, n.factorization p < m.factorization p) →     (∃ q ∈ n.primeFactors, m.factorization q < n.factorization q) →     (∀ p ∈ n.primeFactors,       (n.factorization p < m.factorization p →         p ^ (r * (m.factorization p - n.factorization p)) ∣           sigma r (m / p ^ m.factorization p)) ∧       (m.factorization p < n.factorization p →         p ^ (r * (n.factorization p - m.factorization p)) ∣           sigma r (n / p ^ n.factorization p))) →     sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA1157_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  omega

