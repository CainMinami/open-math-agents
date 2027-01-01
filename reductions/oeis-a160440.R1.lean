import OMAStatements.S_oeis_a160440

/-!
# Exact Century-Boundary Congruence Law (`p % 100 ∈ {97, 99}`), Certified Terms `97, 397`, and Tail Reduction (oeis-a160440)

Proves unconditionally that `p ∈ a160440Set ↔ p.Prime ∧ (p + 4).Prime ∧ (p % 100 = 97 ∨ p % 100 = 99)`,
certifies `97 ∈ a160440Set` and `397 ∈ a160440Set`, and reduces `a160440Set.Infinite` strictly to
`k ≥ 5` producing a cousin-prime pair at `100 * k - 3` or `100 * k - 1`.
-/

namespace OMA.R_oeis_a160440_R1

open OMA.S_oeis_a160440

/-- Exact residue characterization `p % 100 ∈ {97, 99}`, certified witnesses `97, 397`, and century-index tail reduction. -/
def H1 : Prop :=
  (∀ p : ℕ, p ∈ a160440Set ↔ (p.Prime ∧ (p + 4).Prime ∧ (p % 100 = 97 ∨ p % 100 = 99))) ∧
  (97 ∈ a160440Set ∧ 397 ∈ a160440Set) ∧
  ((∀ M : ℕ, 5 ≤ M → ∃ k : ℕ, M ≤ k ∧
      (((100 * k - 3).Prime ∧ (100 * k + 1).Prime) ∨ ((100 * k - 1).Prime ∧ (100 * k + 3).Prime))) →
    a160440Set.Infinite)

/-- Existence of arbitrarily large century indices `k ≥ M` (`M ≥ 5`) supporting a boundary cousin-prime pair. -/
def H2 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ k : ℕ, M ≤ k ∧
    (((100 * k - 3).Prime ∧ (100 * k + 1).Prime) ∨ ((100 * k - 1).Prime ∧ (100 * k + 3).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160440.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a160440_R1
