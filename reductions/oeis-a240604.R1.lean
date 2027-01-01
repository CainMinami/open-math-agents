import OMAStatements.S_oeis_a240604

-- Reduction oeis-a240604.R1 of A240604: Primes p with pi(p), pi(2*p), pi(3*p) and pi(4*p) all prime, where pi(x) denotes the number of primes not exceeding x.
-- Credit: @adavidzh

namespace OMA.R_oeis_a240604_R1
open OMA.S_oeis_a240604

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    {p : ℕ | p.Prime ∧ ∀ k ∈ Finset.Icc 1 n, (Nat.primeCounting (k * p)).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    {p : ℕ | p.Prime ∧ ∀ k ∈ Finset.Icc 1 n, (Nat.primeCounting (k * p)).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a240604.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a240604_R1
