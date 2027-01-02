import OMAReductions.R_oeis_a020665_R1_H1_R2

/-!
Refine H1 at b = 11.
-/

namespace OMA.R_oeis_a020665_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ b : ℕ, 1 < b → b ≤ 11 → Nat.Coprime b 10 → b%100 ≠ 1 → b%100 ≠ 99 →
  ∀ m : ℕ, 1 ≤ m → m ≤ 33 → b^4 ≡ 1 [MOD 10^m] → ¬ b^4 ≡ 1 [MOD 10^(m+1)] →
  ∀ r < 4, (∀ i < min m 32, b^r/10^i%10 ≠ 0) →
  (∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(r+4*t)/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 75, 0 ∈ Nat.digits 10 (b^(r+4*(a+d*i)))) →
  ∃ T : ℕ, ∀ t ≥ T, 0 ∈ Nat.digits 10 (b^(r+4*t))

def H2 : Prop :=
  ∀ b : ℕ, 11 < b → Nat.Coprime b 10 → b%100 ≠ 1 → b%100 ≠ 99 →
  ∀ m : ℕ, 1 ≤ m → m ≤ 33 → b^4 ≡ 1 [MOD 10^m] → ¬ b^4 ≡ 1 [MOD 10^(m+1)] →
  ∀ r < 4, (∀ i < min m 32, b^r/10^i%10 ≠ 0) →
  (∀ D K : ℕ, ∃ t ≥ K, ∀ i < D, b^(r+4*t)/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 75, 0 ∈ Nat.digits 10 (b^(r+4*(a+d*i)))) →
  ∃ T : ℕ, ∀ t ≥ T, 0 ∈ Nat.digits 10 (b^(r+4*t))

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1_H1_R2.H1 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 11
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a020665_R1_H1_R2_H1_R1
