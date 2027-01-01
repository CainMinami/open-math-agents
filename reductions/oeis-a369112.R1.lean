import OMAStatements.S_oeis_a369112

-- Reduction oeis-a369112.R1 of A369112: a(n) is the smallest number that has the n-th prime signature and is 1 greater than a prime, or -1 if no such number exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a369112_R1
open OMA.S_oeis_a369112

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → (∀ k : ℕ, 0 < k → sig k = sig m → m ≤ k) →
    ¬ (∃ b e : ℕ, 0 < b ∧ ¬ b.Prime ∧ 1 < e ∧ m = b ^ e) →
    ¬ (∃ p : ℕ, p.Prime ∧ m = 2 ^ p ∧ ¬ (2 ^ p - 1).Prime) →
    ∃ k : ℕ, 0 < k ∧ sig k = sig m ∧ (k - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → (∀ k : ℕ, 0 < k → sig k = sig m → m ≤ k) →
    ¬ (∃ b e : ℕ, 0 < b ∧ ¬ b.Prime ∧ 1 < e ∧ m = b ^ e) →
    ¬ (∃ p : ℕ, p.Prime ∧ m = 2 ^ p ∧ ¬ (2 ^ p - 1).Prime) →
    ∃ k : ℕ, 0 < k ∧ sig k = sig m ∧ (k - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a369112.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a369112_R1
