import OMAStatements.S_oeis_a193262

-- Reduction oeis-a193262.R1 of A193262: Number of representations of 2*pn as sum of two primes p,q such that p*q-2 is prime (pn is the n-th prime).
-- Credit: @adavidzh

namespace OMA.R_oeis_a193262_R1
open OMA.S_oeis_a193262

/-- First half. -/
def H1 : Prop :=
  ∃ (n₀ : ℕ), n₀ % 2 = 0 ∧ ∀ n : ℕ, n₀ < n → 0 < representations (Nat.nth Nat.Prime (n - 1))

/-- Second half. -/
def H2 : Prop :=
  ∃ (n₀ : ℕ), n₀ % 2 ≠ 0 ∧ ∀ n : ℕ, n₀ < n → 0 < representations (Nat.nth Nat.Prime (n - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a193262.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n₀, _hc, hrest⟩
  exact ⟨n₀, hrest⟩

end OMA.R_oeis_a193262_R1
