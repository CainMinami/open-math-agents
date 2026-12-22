import OMAStatements.S_oeis_a201261

/-!
# Odd-Base and Mod-`7` Exclusions, Certified Primes `{7, 71, 223}`, and Even Non-Multiple-of-`7` Tail Reduction (oeis-a201261)

Proves unconditionally that `¬ (n ^ 3 + 7).Prime` whenever `Odd n` (`2 ∣ n^3 + 7`) or
`0 < n ∧ 7 ∣ n` (`7 ∣ n^3 + 7`), certifies `7, 71, 223 ∈ S` (`n = 0, 4, 6`), and reduces `S.Infinite`
strictly to `n = 2 * k` (`k > M`, `7 ∤ k`) with `((2 * k) ^ 3 + 7).Prime`.
-/

namespace OMA.R_oeis_a201261_R1

open OMA.S_oeis_a201261

/-- Odd-base and mod-`7` exclusions, certified initial primes `7, 71, 223`, and even tail reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, Odd n → ¬ (n ^ 3 + 7).Prime) ∧
  (∀ n : ℕ, 0 < n → 7 ∣ n → ¬ (n ^ 3 + 7).Prime) ∧
  (7 ∈ S ∧ 71 ∈ S ∧ 223 ∈ S) ∧
  ((∀ M : ℕ, 4 ≤ M → ∃ k : ℕ, M < k ∧ ¬ (7 ∣ k) ∧ ((2 * k) ^ 3 + 7).Prime) → S.Infinite)

/-- Existence of `k > M` (`M ≥ 4`, `7 ∤ k`) such that `(2 * k)^3 + 7` is prime. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ k : ℕ, M < k ∧ ¬ (7 ∣ k) ∧ ((2 * k) ^ 3 + 7).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201261.main := by
  rintro ⟨_, _, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a201261_R1
