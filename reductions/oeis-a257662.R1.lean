import OMAStatements.S_oeis_a257662

-- Reduction oeis-a257662.R1 of A257662: Least prime q such that p(q*n) is prime, where p(.) is the partition function given by A000041.
-- Credit: @adavidzh

namespace OMA.R_oeis_a257662_R1
open OMA.S_oeis_a257662

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
      ∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ (Fintype.card (Nat.Partition (r * n))).Prime} q

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
      ∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ (Fintype.card (Nat.Partition (r * n))).Prime} q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a257662.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a257662_R1
