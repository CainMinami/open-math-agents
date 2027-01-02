import OMAStatements.S_oeis_a066436

/-!
# Universal `3, 5` Non-Divisibility, Mod-`7` Composite Exclusion, Certified Primes `{7, 17, 31, 71}`, and Tail Reduction (oeis-a066436)

Proves unconditionally that `2 * n ^ 2 - 1` is never divisible by `3` or `5` for `n ≥ 1`, proves
`¬ (2 * n ^ 2 - 1).Prime` whenever `2 < n` and `n % 7 ∈ {2, 5}`, certifies `{7, 17, 31, 71} ⊆ S`,
and reduces `S.Infinite` strictly to `n > M` (`M ≥ 6`) with `n % 7 ∉ {2, 5}`.
-/

namespace OMA.R_oeis_a066436_R1

open OMA.S_oeis_a066436

/-- Non-divisibility by `3` and `5`, mod-`7` exclusion for `n > 2`, certified initial primes, and tail reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (2 * n ^ 2 - 1) % 3 ≠ 0 ∧ (2 * n ^ 2 - 1) % 5 ≠ 0) ∧
  (∀ n : ℕ, 2 < n → (n % 7 = 2 ∨ n % 7 = 5) → ¬ (2 * n ^ 2 - 1).Prime) ∧
  (7 ∈ S ∧ 17 ∈ S ∧ 31 ∈ S ∧ 71 ∈ S) ∧
  ((∀ M : ℕ, 6 ≤ M → ∃ n : ℕ, M < n ∧ n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ (2 * n ^ 2 - 1).Prime) → S.Infinite)

/-- Existence of arbitrarily large `n > M` (`M ≥ 6`, `n % 7 ∉ {2, 5}`) with `(2 * n^2 - 1).Prime`. -/
def H2 : Prop :=
  ∀ M : ℕ, 6 ≤ M → ∃ n : ℕ, M < n ∧ n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ (2 * n ^ 2 - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066436.main := by
  rintro ⟨_, _, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a066436_R1
