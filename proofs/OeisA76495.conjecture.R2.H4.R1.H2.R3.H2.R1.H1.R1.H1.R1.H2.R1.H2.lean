import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1_H1_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA76495.conjecture.R2.H4.R1.H2.R3.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ a t s : ℕ, 300 < a → a ≤ 300 → a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →     ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →     2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro a _ _ hgt hle
  exact (Nat.not_lt.mpr hle hgt).elim
