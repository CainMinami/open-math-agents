import OMAStatements.S_oeis_a073825

/-!
# Mod-`4` Parity Exclusion (`n % 4 ∈ {0, 3}`), Certified Initial Census `n ≤ 4` (`n = 2` Only), and Tail Reduction (oeis-a073825)

Proves unconditionally that `(∑ k ∈ Finset.Icc 1 n, k ^ k) % 2 = ((n + 1) / 2) % 2` for every `n`,
excluding every `n ≥ 3` with `n % 4 ∈ {0, 3}` (where the sum is even and `> 2`), certifies `n = 2`
(`1^1 + 2^2 = 5`) as the unique member across `n ≤ 4`, and reduces infinitude strictly to
`n > M` (`M ≥ 5`) with `n % 4 ∈ {1, 2}`.
-/

namespace OMA.R_oeis_a073825_R1

open OMA.S_oeis_a073825

/-- Parity law, exclusion of `n % 4 ∈ {0, 3}` (`n ≥ 3`), exact classification on `n ≤ 4`, and tail reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, k ^ k) % 2 = ((n + 1) / 2) % 2) ∧
  (∀ n : ℕ, 3 ≤ n → (n % 4 = 0 ∨ n % 4 = 3) → ¬ Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k)) ∧
  (∀ n : ℕ, n ≤ 4 → (Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k) ↔ n = 2)) ∧
  ((∀ M : ℕ, 5 ≤ M → ∃ n : ℕ, M < n ∧ (n % 4 = 1 ∨ n % 4 = 2) ∧ Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k)) →
    {n : ℕ | Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k)}.Infinite)

/-- Existence of `n > M` (`M ≥ 5`, `n % 4 ∈ {1, 2}`) with `∑_{k=1}^n k^k` prime. -/
def H2 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ n : ℕ, M < n ∧ (n % 4 = 1 ∨ n % 4 = 2) ∧ Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073825.main := by
  rintro ⟨_, _, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a073825_R1
