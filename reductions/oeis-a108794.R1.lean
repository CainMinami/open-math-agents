import OMAStatements.S_oeis_a108794

/-!
# Modulo-`6` Twin-Prime Sieve (`p % 6 = 5`), Exclusion of `p < 11`, and Pair `p = 149` (oeis-a108794)

For `p = 3` and `p = 5`, `10^1 - p ∈ {7, 5}` is prime rather than semiprime, so every twin prime
pair `(p, p + 2)` in `A108794` satisfies `11 ≤ p ∧ p % 6 = 5`; certifying `p = 149` (`851 = 23 * 37`,
`849 = 3 * 283`) reduces `oeis-a108794` to unboundedness above `149`.
-/

namespace OMA.R_oeis_a108794_R1

open OMA.S_oeis_a108794

/-- Modulo-`6` & `11 ≤ p` bound on every qualifying twin prime, witness `p = 149`, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ p : ℕ, IsA108794 p → IsA108794 (p + 2) → 11 ≤ p ∧ p % 6 = 5) ∧
  (IsA108794 149 ∧ IsA108794 151) ∧
  ((∀ M : ℕ, 149 ≤ M → ∃ p : ℕ, M < p ∧ p % 6 = 5 ∧ IsA108794 p ∧ IsA108794 (p + 2)) →
    {p : ℕ | IsA108794 p ∧ IsA108794 (p + 2)}.Infinite)

/-- Existence of arbitrarily large `p > 149` (`p % 6 = 5`) with `IsA108794 p ∧ IsA108794 (p + 2)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 149 ≤ M → ∃ p : ℕ, M < p ∧ p % 6 = 5 ∧ IsA108794 p ∧ IsA108794 (p + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108794.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a108794_R1
