import OMAReductions.R_oeis_a020665_R1_H3_R2

/-!
Refine H1 at b = 11.
-/

namespace OMA.R_oeis_a020665_R1_H3_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ b : ℕ, 1 < b → b ≤ 11 → ¬ 2 ∣ b → 5 ∣ b → b^2 ≡ 1 [MOD 8] → ¬ b^2 ≡ 1 [MOD 16] →
  (∀ D K : ℕ, ∃ k : ℕ, max K D ≤ k ∧ k < max K D + 2*2^(D-3) ∧ k%2=1 ∧
     ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 40, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%4 ≠ 0 → 0 ∈ Nat.digits 10 (b^k)

def H2 : Prop :=
  ∀ b : ℕ, 11 < b → ¬ 2 ∣ b → 5 ∣ b → b^2 ≡ 1 [MOD 8] → ¬ b^2 ≡ 1 [MOD 16] →
  (∀ D K : ℕ, ∃ k : ℕ, max K D ≤ k ∧ k < max K D + 2*2^(D-3) ∧ k%2=1 ∧
     ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 40, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%4 ≠ 0 → 0 ∈ Nat.digits 10 (b^k)

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1_H3_R2.H1 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 11
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a020665_R1_H3_R2_H1_R1
