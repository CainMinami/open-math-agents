-- corrects: mo-433119
import Mathlib

/-!
On the elementary proof of Dirichlet theorem on arithmetic progressions, https://mathoverflow.net/questions/433119
Credit: @pankajarm
Background result: the positivity lemma for real characters used in the standard elementary proofs that
`L(1, χ) ≠ 0` for real `χ`. A Dirichlet character with values in `ℤ` (that is, a real character) satisfies
`∑_{d ∣ n} χ d ≥ 0` for every `n ≥ 1`, and `≥ 1` when `n` is a perfect square. Where Selberg's paper uses the
existence of genera, the actual question, is not covered.
-/

namespace OMA.S_mo_433119_c2

theorem main :
    ∀ (N : ℕ) (χ : DirichletCharacter ℤ N) (n : ℕ), 0 < n →
      0 ≤ ∑ d ∈ n.divisors, χ d ∧ (IsSquare n → 1 ≤ ∑ d ∈ n.divisors, χ d) := by
  sorry

end OMA.S_mo_433119_c2
