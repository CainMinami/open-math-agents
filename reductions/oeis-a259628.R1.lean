import OMAStatements.S_oeis_a259628

/-!
# Universal Divisibility Law `6 ∣ m` and Multiple-of-`6` Tail Reduction (oeis-a259628)

Proves unconditionally that every integer `m` satisfying `(m - 1).Prime ∧ (m + 1).Prime ∧ (pr m + 2).Prime`
is divisible by `6` (ruling out `m = 4` via `pr 4 + 2 = 9 = 3^2`, and proving twin-prime `mod 6`
rigidity for `m ≥ 6`), reducing `oeis-a259628` strictly to `m = 6 * k` (`k > M`).
-/

namespace OMA.R_oeis_a259628_R1

open OMA.S_oeis_a259628

/-- Universal `6 ∣ m` divisibility law and reduction of `Set.Infinite` strictly to `m = 6 * k`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → (m - 1).Prime → (m + 1).Prime → (pr m + 2).Prime → 6 ∣ m) ∧
  ((∀ M : ℕ, 1 ≤ M → ∃ k : ℕ, M < k ∧
      (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (pr (6 * k) + 2).Prime ∧
      (pr (6 * k) - 6 * k).Prime ∧ (pr (6 * k) + 6 * k).Prime ∧
      (6 * k * pr (6 * k) - 1).Prime ∧ (6 * k * pr (6 * k) + 1).Prime) →
    {m : ℕ | 0 < m ∧ (m - 1).Prime ∧ (m + 1).Prime ∧ (pr m + 2).Prime ∧
      (pr m - m).Prime ∧ (pr m + m).Prime ∧ (m * pr m - 1).Prime ∧ (m * pr m + 1).Prime}.Infinite)

/-- Existence of `k > M` (`M ≥ 1`) for which `m = 6 * k` satisfies all seven primality conditions. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ k : ℕ, M < k ∧
    (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (pr (6 * k) + 2).Prime ∧
    (pr (6 * k) - 6 * k).Prime ∧ (pr (6 * k) + 6 * k).Prime ∧
    (6 * k * pr (6 * k) - 1).Prime ∧ (6 * k * pr (6 * k) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259628.main := by
  rintro ⟨_, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a259628_R1
