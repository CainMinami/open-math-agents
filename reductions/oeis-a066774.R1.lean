import OMAStatements.S_oeis_a066774

/-!
# Exact Prefix `a 1..5 = [4, 13, 15, 19, 21]` Certifying `k = 2, 4` for oeis-a066774

Evaluates `a 1 = 4, a 2 = 13, a 3 = 15, a 4 = 19, a 5 = 21`, excluding `k = 1` (`13 ≠ 6`),
certifying `k = 2` (`15 = 13 + 2`) and `k = 4` (`21 = 19 + 2`), and reducing `.Infinite`
to set-free unboundedness `∀ M ≥ 4, ∃ k > M, a (k + 1) = a k + 2`.
-/

namespace OMA.R_oeis_a066774_R1

open OMA.S_oeis_a066774

/-- Certified terms `a 1..5`, gap-`2` occurrences at `k = 2, 4`, and unboundedness reduction. -/
def H1 : Prop :=
  (a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 15 ∧ a 4 = 19 ∧ a 5 = 21) ∧
  (a 2 ≠ a 1 + 2 ∧ a 3 = a 2 + 2 ∧ a 5 = a 4 + 2) ∧
  ((∀ M : ℕ, 4 ≤ M → ∃ k : ℕ, M < k ∧ a (k + 1) = a k + 2) →
    {k : ℕ | 1 ≤ k ∧ a (k + 1) = a k + 2}.Infinite)

/-- Existence of arbitrarily large indices `k > 4` with `a (k + 1) = a k + 2`. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ k : ℕ, M < k ∧ a (k + 1) = a k + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066774.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a066774_R1
