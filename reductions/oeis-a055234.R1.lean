import OMAStatements.S_oeis_a055234
import Mathlib

/-!
# Reduction R1 for oeis-a055234

Credit: @svengeboers

Splits Firoozbakht's conjecture `∀ n ≥ 1, ∃ x > 0, σ(x) = n * φ(x)` into the finite
base cases `1 ≤ n ≤ 6` (`H1`) and the remaining tail `7 ≤ n` (`H2`).
-/

namespace OMA.R_oeis_a055234_R1

open OMA.S_oeis_a055234

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ x : ℕ, 0 < x ∧ ∑ d ∈ x.divisors, d = n * Nat.totient x

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ x : ℕ, 0 < x ∧ ∑ d ∈ x.divisors, d = n * Nat.totient x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055234.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 6
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a055234_R1
