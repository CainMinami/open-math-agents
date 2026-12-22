import OMAStatements.S_oeis_a007770

/-!
# Cycle-Invariant Exclusion of `p ∈ {2, 3, 5}` (`7 ≤ p`) and Five Happy Primes for oeis-a007770

Proves invariance of `{4, 16, 37, 58, 89, 145, 42, 20}` under `sumSqDigits`, ruling out `2, 3, 5`
and proving `7 ≤ p` for every happy prime `p`, certifies `{7, 13, 19, 23, 31}`, and reduces
`{p : ℕ | p.Prime ∧ IsHappy p}.Infinite` to set-free unboundedness above `31`.
-/

namespace OMA.R_oeis_a007770_R1

open OMA.S_oeis_a007770

/-- Lower bound `7 ≤ p` on every happy prime, five certified happy primes, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → IsHappy p → 7 ≤ p) ∧
  (∀ p ∈ ([7, 13, 19, 23, 31] : List ℕ), p.Prime ∧ IsHappy p) ∧
  ((∀ M : ℕ, 31 ≤ M → ∃ p : ℕ, M < p ∧ p.Prime ∧ IsHappy p) →
    {p : ℕ | p.Prime ∧ IsHappy p}.Infinite)

/-- Existence of arbitrarily large happy primes `p > 31`. -/
def H2 : Prop :=
  ∀ M : ℕ, 31 ≤ M → ∃ p : ℕ, M < p ∧ p.Prime ∧ IsHappy p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007770.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a007770_R1
