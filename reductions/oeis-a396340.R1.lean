import OMAStatements.S_oeis_a396340

-- Reduction oeis-a396340.R1 of A396340: Primes prime(k) such that prime(k) - prime(k-1) is a Fibonacci number.
-- Credit: @adavidzh

namespace OMA.R_oeis_a396340_R1
open OMA.S_oeis_a396340

/-- First half. -/
def H1 : Prop :=
  ∀ (bound : ℕ), bound % 2 = 0 → ∃ p q : ℕ,
    bound < q ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    (¬ ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q) ∧ (∃ k : ℕ, q - p = Nat.fib k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (bound : ℕ), bound % 2 ≠ 0 → ∃ p q : ℕ,
    bound < q ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    (¬ ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q) ∧ (∃ k : ℕ, q - p = Nat.fib k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a396340.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro bound
  by_cases hc : bound % 2 = 0
  · exact @h1 bound hc
  · exact @h2 bound hc

end OMA.R_oeis_a396340_R1
