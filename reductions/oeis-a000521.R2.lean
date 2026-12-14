import OMAStatements.S_oeis_a000521

/-!
Reduction R2 for `oeis-a000521`.

Splits the two j-invariant coefficient conjectures cleanly:
* `H1`: no coefficient `a n` is a perfect power `m ^ k` with `k ≥ 2`;
* `H2`: strict log-concavity `(a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n`.
-/

namespace OMA.R_oeis_a000521_R2

open OMA.S_oeis_a000521

/-- No coefficient of the modular j-invariant is a nontrivial integer perfect power. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ ∃ (m : ℤ) (k : ℕ), 2 ≤ k ∧ a n = m ^ k

/-- Strict log-concavity of the modular j-invariant coefficients. -/
def H2 : Prop :=
  ∀ n : ℕ, (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000521.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000521_R2
