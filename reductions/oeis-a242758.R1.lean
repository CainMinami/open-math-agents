import OMAStatements.S_oeis_a242758

-- Reduction oeis-a242758.R1 of A242758: Smallest even k such that lpf(k-1) > lpf(k-3) >= prime(n), where lpf=least prime factor (A020639).
-- Credit: @adavidzh

namespace OMA.R_oeis_a242758_R1
open OMA.S_oeis_a242758

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n →
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 1) ∧
      Nat.minFac (k - 1) < Nat.minFac (k - 3)) ∧
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 3) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n →
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 1) ∧
      Nat.minFac (k - 1) < Nat.minFac (k - 3)) ∧
    (∃ k : ℕ, Even k ∧ 3 < k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
      ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
      Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 3) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242758.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242758_R1
