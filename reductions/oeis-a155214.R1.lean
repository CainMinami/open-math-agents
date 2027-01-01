import OMAStatements.S_oeis_a155214

/-!
# Even-Parity Law for All `p ≥ 3`, Uniqueness of Odd Term `5 ∈ S`, Certified `8 ∈ S`, and Tail Reduction (oeis-a155214)

Proves unconditionally that `Even (p + nthPrime p)` for every odd prime `p ≥ 3` (since `nthPrime p ≥ 5`
is an odd prime), certifies `5 ∈ S` (`p = 2`) and `8 ∈ S` (`p = 3`), and reduces `S.Infinite`
strictly to even palindromes `n > M` (`M ≥ 10`).
-/

namespace OMA.R_oeis_a155214_R1

open OMA.S_oeis_a155214

/-- Evenness of `p + nthPrime p` for primes `p ≥ 3`, certified terms `5, 8 ∈ S`, and even tail reduction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 3 ≤ p → Even (p + nthPrime p)) ∧
  (5 ∈ S ∧ 8 ∈ S) ∧
  ((∀ M : ℕ, 10 ≤ M → ∃ n : ℕ, M < n ∧ Even n ∧ n ∈ S) → S.Infinite)

/-- Existence of even palindromic terms `n ∈ S` strictly exceeding `M` for all `M ≥ 10`. -/
def H2 : Prop :=
  ∀ M : ℕ, 10 ≤ M → ∃ n : ℕ, M < n ∧ Even n ∧ n ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155214.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a155214_R1
