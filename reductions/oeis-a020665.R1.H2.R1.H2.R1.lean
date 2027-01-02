import OMAReductions.R_oeis_a020665_R1_H2_R1

/-!
Refine H2 at b = 11.
-/

namespace OMA.R_oeis_a020665_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ b : ℕ, 1 < b → b ≤ 11 → 2 ∣ b → ¬ 5 ∣ b → ¬ b^2 ≡ 1 [MOD 5^5] →
  ∀ m : ℕ, 5 ≤ m → m ≤ 16 → b^4 ≡ 1 [MOD 5^m] → ¬ b^4 ≡ 1 [MOD 5^(m+1)] →
  (∀ D K : ℕ, ∃ S : Finset ℕ, S.card = 4^(D-m) ∧ ∀ k ∈ S, max K D ≤ k ∧
     k < max K D + 4*5^(D-m) ∧ ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 99, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%2 = 1 → (7 ≤ m → b^k%5 = 2) → 0 ∈ Nat.digits 10 (b^k)

def H2 : Prop :=
  ∀ b : ℕ, 11 < b → 2 ∣ b → ¬ 5 ∣ b → ¬ b^2 ≡ 1 [MOD 5^5] →
  ∀ m : ℕ, 5 ≤ m → m ≤ 16 → b^4 ≡ 1 [MOD 5^m] → ¬ b^4 ≡ 1 [MOD 5^(m+1)] →
  (∀ D K : ℕ, ∃ S : Finset ℕ, S.card = 4^(D-m) ∧ ∀ k ∈ S, max K D ≤ k ∧
     k < max K D + 4*5^(D-m) ∧ ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 99, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%2 = 1 → (7 ≤ m → b^k%5 = 2) → 0 ∈ Nat.digits 10 (b^k)

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 11
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a020665_R1_H2_R1_H2_R1
