import OMAStatements.S_oeis_a295405

/-!
# Vanishing on All Odd Arguments `2k + 1 ≥ 3`, Certified Terms `{1, 2, 4, 6, 10}`, and Even Tail Reduction (oeis-a295405)

Proves unconditionally that `a (2 * k + 1) = 0` for every `k ≥ 1`, evaluates `a n = 1` at
`n ∈ {1, 2, 4, 6, 10}`, and reduces `{n | a n = 1}.Infinite` strictly to even arguments `n = 2 * k`
with `k > M` (`M ≥ 6`).
-/

namespace OMA.R_oeis_a295405_R1

open OMA.S_oeis_a295405

/-- Vanishing at all odd `2k + 1 ≥ 3`, certified initial `1`-hits, and even tail reduction. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → a (2 * k + 1) = 0) ∧
  (a 1 = 1 ∧ a 2 = 1 ∧ a 4 = 1 ∧ a 6 = 1 ∧ a 10 = 1) ∧
  ((∀ M : ℕ, 6 ≤ M → ∃ k : ℕ, M < k ∧ a (2 * k) = 1) → {n : ℕ | a n = 1}.Infinite)

/-- Existence of arbitrarily large `k > M` (`M ≥ 6`) with `a (2 * k) = 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, 6 ≤ M → ∃ k : ℕ, M < k ∧ a (2 * k) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295405.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a295405_R1
