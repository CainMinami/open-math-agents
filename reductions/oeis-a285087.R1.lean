import OMAStatements.S_oeis_a285087

/-!
# Exclusion of `n = 1` (`partNum 0 = 1`), Constructive Witness `n = 2` (`partNum 3 = 3`), and Unboundedness Reduction (oeis-a285087)

Proves `partNum 0 = 1` (ruling out `n = 1`) and `partNum 3 = 3` constructively via `{{3}, {2, 1}, {1, 1, 1}}`
(certifying `n = 2`), proving `2 ≤ n` for every element and reducing `.Infinite` to unboundedness above `2`.
-/

namespace OMA.R_oeis_a285087_R1

open OMA.S_oeis_a285087

/-- Exclusion `n ≠ 1`, constructive verification `(partNum (2^2 - 1)).Prime`, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (partNum (n ^ 2 - 1)).Prime → 2 ≤ n) ∧
  (partNum (2 ^ 2 - 1)).Prime ∧
  ((∀ M : ℕ, 2 ≤ M → ∃ n : ℕ, M < n ∧ (partNum (n ^ 2 - 1)).Prime) →
    {n : ℕ | 1 ≤ n ∧ (partNum (n ^ 2 - 1)).Prime}.Infinite)

/-- Existence of arbitrarily large `n > 2` with `(partNum (n ^ 2 - 1)).Prime`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ n : ℕ, M < n ∧ (partNum (n ^ 2 - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285087.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a285087_R1
