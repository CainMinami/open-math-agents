import OMAReductions.R_OeisA1157_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1

-- Step OeisA1157.conjecture.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA1157.conjecture.R2.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @romanturtle3126
-- H2 := ∀ r n m : ℕ, 300 < r → r ≤ 300 → r.Prime → 0 < n → 0 < m → 2 ∣ n → 2 ∣ m →     n.factorization 2 ≠ m.factorization 2 →     ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →     2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →     (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →     (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →       p ^ (r * (m.factorization p - n.factorization p)) ∣ sigma r (m / p ^ m.factorization p)) →     (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →       p ^ (r * (n.factorization p - m.factorization p)) ∣ sigma r (n / p ^ n.factorization p)) →     sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA1157_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  omega

