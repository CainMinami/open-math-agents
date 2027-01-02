import OMAStatements.S_oeis_a014617

/-!
# Odd-Composite Endpoint Condition, Exclusion of `m ≤ 3`, and First Term `m = 4` (oeis-a014617)

At `k = 0`, `Nat.nth Nat.Prime 0 = 2`, so every `m ≥ 1` in the zero-antidiagonal set must have
`Odd (Nat.nth IsComposite (m - 1))`; since the first four composites are `4, 6, 8, 9`, this rules out
`m ∈ {1, 2, 3}` (`4 ≤ m`) and certifies `m = 4`, reducing `oeis-a014617` to unboundedness above `4`.
-/

namespace OMA.R_oeis_a014617_R1

open OMA.S_oeis_a014617

/-- Lower bound `4 ≤ m`, certified base `m = 4`, and set-free unboundedness reduction for `oeis-a014617`. -/
def H1 : Prop :=
  (∀ m : ℕ, m ≥ 1 →
    (∀ k : ℕ, k < m → ¬ (Nat.nth Nat.Prime k ∣ Nat.nth IsComposite (m - 1 - k))) → 4 ≤ m) ∧
  (∀ k : ℕ, k < 4 → ¬ (Nat.nth Nat.Prime k ∣ Nat.nth IsComposite (4 - 1 - k))) ∧
  ((∀ M : ℕ, 4 ≤ M → ∃ m : ℕ, M < m ∧
      ∀ k : ℕ, k < m → ¬ (Nat.nth Nat.Prime k ∣ Nat.nth IsComposite (m - 1 - k))) →
    Set.Infinite
      {m : ℕ | m ≥ 1 ∧ ∀ k : ℕ, k < m →
        ¬ (Nat.nth Nat.Prime k ∣ Nat.nth IsComposite (m - 1 - k))})

/-- Existence of arbitrarily large zero-only antidiagonal indices `m > 4` in the prime-composite array. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ m : ℕ, M < m ∧
    ∀ k : ℕ, k < m → ¬ (Nat.nth Nat.Prime k ∣ Nat.nth IsComposite (m - 1 - k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014617.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a014617_R1
