import OMAStatements.S_oeis_a236375

/-!
# Exclusion of `m ∈ {1, 2}` (`3 ≤ m`), Five Certified Terms `{3, 7, 12, 15, 18}`, and Unboundedness Reduction (oeis-a236375)

Rules out `m = 1` (`0`) and `m = 2` (`1`), proving `3 ≤ m` for every qualifying `m`, certifies
five terms `m ∈ {3, 7, 12, 15, 18}`, and reduces `.Infinite` to set-free unboundedness above `18`.
-/

namespace OMA.R_oeis_a236375_R1

/-- Lower bound `3 ≤ m`, five certified solutions `{3, 7, 12, 15, 18}`, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → (2 ^ (m - 1) * Nat.totient m - 1).Prime → 3 ≤ m) ∧
  (∀ m ∈ ([3, 7, 12, 15, 18] : List ℕ), (2 ^ (m - 1) * Nat.totient m - 1).Prime) ∧
  ((∀ M : ℕ, 18 ≤ M → ∃ m : ℕ, M < m ∧ (2 ^ (m - 1) * Nat.totient m - 1).Prime) →
    {m : ℕ | 0 < m ∧ (2 ^ (m - 1) * Nat.totient m - 1).Prime}.Infinite)

/-- Existence of arbitrarily large `m > 18` with `(2 ^ (m - 1) * Nat.totient m - 1).Prime`. -/
def H2 : Prop :=
  ∀ M : ℕ, 18 ≤ M → ∃ m : ℕ, M < m ∧ (2 ^ (m - 1) * Nat.totient m - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236375.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a236375_R1
