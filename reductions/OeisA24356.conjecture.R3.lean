import FormalConjectures.OEIS.«24356»

namespace OMA.R_OeisA24356_conjecture_R3

/-- Verification of the conjecture for all Hankel matrix orders `n ≤ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → (OeisA24356.a n = 0 ↔ n = 4)

/-- Nonvanishing of the prime Hankel determinant for all orders `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → OeisA24356.a n ≠ 0

theorem main : H1 → H2 → type_of% @OeisA24356.conjecture := by
  intro h1 h2 n
  by_cases hn : n ≤ 4
  · exact h1 n hn
  · have h5 : 5 ≤ n := by omega
    constructor
    · intro hz
      exact False.elim (h2 n h5 hz)
    · intro heq
      omega

end OMA.R_OeisA24356_conjecture_R3
