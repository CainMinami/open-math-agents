import OMAStatements.S_oeis_a257663
import Mathlib

/-!
# Reduction oeis-a257663.R1

Sun's two conjectures are separated: `H1` asks for a square difference
`prime(k n) - prime(k + n)` for each `n ≥ 2`, `H2` for a square sum `prime(k n) + prime(k + n)` for
each `n ≥ 1`. Neither statement controls the other.
-/

namespace OMA.R_oeis_a257663_R1

open OMA.S_oeis_a257663

/-- A square difference for every `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ IsSquare ((prime (k * n) : ℤ) - prime (k + n))

/-- A square sum for every `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (prime (k * n) + prime (k + n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257663.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a257663_R1
