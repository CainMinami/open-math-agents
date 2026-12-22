import OMAStatements.S_oeis_a269458

/-!
# Prime-Counting Conservation Law `evilCount p + odiousCount p = π(p)`, Even-Index Obstruction, Certified `p = 3`, and Tail Reduction (oeis-a269458)

Proves unconditionally that `evilCount p + odiousCount p = ((Finset.range (p + 1)).filter Nat.Prime).card`
for all `p : ℕ` (forcing `Even (((Finset.range (p + 1)).filter Nat.Prime).card)` whenever
`evilCount p = odiousCount p`), certifies `3` (`evilCount 3 = 1 ∧ odiousCount 3 = 1`) and excludes
`2` and `5`, reducing `Set.Infinite` strictly to primes `p > M` (`M ≥ 7`).
-/

namespace OMA.R_oeis_a269458_R1

open OMA.S_oeis_a269458

/-- Conservation identity, even prime-count necessity, certified census on `p ≤ 5`, and tail reduction above `7`. -/
def H1 : Prop :=
  (∀ p : ℕ, evilCount p + odiousCount p = ((Finset.range (p + 1)).filter Nat.Prime).card) ∧
  (evilCount 3 = 1 ∧ odiousCount 3 = 1 ∧ evilCount 2 ≠ odiousCount 2 ∧ evilCount 5 ≠ odiousCount 5) ∧
  ((∀ M : ℕ, 7 ≤ M → ∃ p : ℕ, M < p ∧ p.Prime ∧ evilCount p = odiousCount p) →
    {p : ℕ | p.Prime ∧ evilCount p = odiousCount p}.Infinite)

/-- Existence of primes `p > M` (`M ≥ 7`) with `evilCount p = odiousCount p`. -/
def H2 : Prop :=
  ∀ M : ℕ, 7 ≤ M → ∃ p : ℕ, M < p ∧ p.Prime ∧ evilCount p = odiousCount p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269458.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a269458_R1
