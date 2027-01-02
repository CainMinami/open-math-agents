import OMAStatements.S_oeis_a236470
import Mathlib

/-!
# Reduction oeis-a236470.R1

The conjecture says `a(n) > 0` for `n > 948`. `H1` is the finite range `948 < n ≤ 1000`, checked
by computation in its proof file. `H2` is the open tail `n > 1000`.
-/

namespace OMA.R_oeis_a236470_R1

open OMA.S_oeis_a236470

/-- The finite range `948 < n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 948 < n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ k < n ∧
      (prime k + Nat.totient (n - k)).Prime ∧ (prime k + Nat.totient (n - k) + 2).Prime ∧
      (prime (prime k + Nat.totient (n - k)) + 2).Prime

/-- The open tail `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
      (prime k + Nat.totient (n - k)).Prime ∧ (prime k + Nat.totient (n - k) + 2).Prime ∧
      (prime (prime k + Nat.totient (n - k)) + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236470.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1000 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a236470_R1
