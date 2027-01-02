import OMAReductions.R_oeis_a138572_R1

/-!
Split H1 at M = 300.
-/

namespace OMA.R_oeis_a138572_R1_H1_R1

open OMA.S_oeis_a138572

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → ∃ m k : ℕ, M ≤ m ∧ m ≤ k ∧ Odd k ∧
    4 ^ m ≤ k + m * 2 ^ m ∧ k ≤ 4 ^ m + m * 2 ^ m ∧
    3 * m * 2 ^ m ∣ (((Nat.digits 2 (k ^ k)).sum - m * k) +
      (m * k - (Nat.digits 2 (k ^ k)).sum))

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ m k : ℕ, M ≤ m ∧ m ≤ k ∧ Odd k ∧
    4 ^ m ≤ k + m * 2 ^ m ∧ k ≤ 4 ^ m + m * 2 ^ m ∧
    3 * m * 2 ^ m ∣ (((Nat.digits 2 (k ^ k)).sum - m * k) +
      (m * k - (Nat.digits 2 (k ^ k)).sum))

theorem main : H1 → H2 → OMA.R_oeis_a138572_R1.H1 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_oeis_a138572_R1_H1_R1
