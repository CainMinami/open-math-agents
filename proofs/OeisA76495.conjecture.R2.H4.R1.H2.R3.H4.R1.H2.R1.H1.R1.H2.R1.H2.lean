import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H4.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA76495.conjecture.R2.H4.R1.H2.R3.H4.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ a s k : ℕ, 300 < a → a ≤ 300 → 20 ∣ a+1 → Nat.Coprime 2 s → Nat.Coprime 209715 s →     455 ≤ k → 5 ∣ k → 10^200 ≤ s.primeFactors.card →     2^(a+1)-1 ∣ k*s^2+10 → sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a s k hlt hle
  exact (Nat.lt_irrefl 300 (Nat.lt_of_lt_of_le hlt hle)).elim
