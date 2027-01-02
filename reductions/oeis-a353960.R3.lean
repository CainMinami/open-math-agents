import OMAStatements.S_oeis_a353960

-- Reduction oeis-a353960.R3 of A353960: a(1)=1. Thereafter, if a(n) has occurred k (>1) times in a(j), 1 <= j <= n then a(n+1) = k*a(n). If a(n) is a first occurrence, a(
-- Credit: @adavidzh

namespace OMA.R_oeis_a353960_R3
open OMA.S_oeis_a353960

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 2 ≤ m →
    Set.Finite {n : ℕ | 1 ≤ n ∧ a n = m} ∧
      C m = A125057 m + ((Nat.divisors m).filter (fun d => 1 < d ∧ d ≤ C (m / d))).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 2 ≤ m →
    Set.Finite {n : ℕ | 1 ≤ n ∧ a n = m} ∧
      C m = A125057 m + ((Nat.divisors m).filter (fun d => 1 < d ∧ d ≤ C (m / d))).card

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a353960.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a353960_R3
