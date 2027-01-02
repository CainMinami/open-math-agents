import OMAReductions.R_oeis_a273021_c2_R1
import Mathlib

/-!
# Reduction oeis-a273021-c2.R1.H2.R1: two more families for even squarefree m

Target: `OMA.R_oeis_a273021_c2_R1.H2`, two distinct representations for the residual squarefree
`m ≡ 2 (mod 4)` with `m > 8191` outside the Gaussian, composite `Z[√-2]` and `6 * Gaussian` cases.

Proved here (family `F5`): if `m = 2 a^2 + 4 b^2` with `0 < a ≤ b`, then
`(0, a, 2 b, a)` with `t = 0` and `(b, b, b - a, b + a)` with `t = b - a` are two distinct
representations. Among others this covers `m = 2 p` for every prime `p ≡ 3 (mod 8)` whose
representation `p = a^2 + 2 b^2` has `a ≤ b`.

Remaining:
* `H1` (Eisenstein family): every prime factor of `m / 2` is `3` or `≡ 1 (mod 3)`. Then
  `m / 2 = w^2 + w z + z^2` with `0 < w`, `0 < z`, `w ≠ z`, and `(0, w + z, z, w)` with `t = z`
  and `(0, w + z, w, z)` with `t = w` are two distinct representations, since
  `2 x y + y z - z w - w x = z (y - w)` when `x = 0`.
* `H2`: the residual cases outside both families.
-/

namespace OMA.R_oeis_a273021_c2_R1_H2_R1

/-- Eisenstein family: every prime factor of `m / 2` is `3` or `≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 8191 < m → Squarefree m → m % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ∣ m / 2 → r = 3 ∨ r % 3 = 1) →
    ∃ x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ,
      0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
      2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
      0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
      2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
      (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)

/-- Residual even squarefree cases outside the Eisenstein family and the family
`m = 2 a^2 + 4 b^2` with `0 < a ≤ b`. -/
def H2 : Prop :=
  ∀ m : ℕ, 8191 < m → Squarefree m → m % 4 = 2 →
    ¬ (∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r % 4 = 1) →
    ¬ (¬ (m / 2).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 2 → r % 8 = 1 ∨ r % 8 = 3) →
    ¬ (6 ∣ m ∧ ¬ (m / 6).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 6 → r % 4 = 1) →
    ¬ (∀ r : ℕ, r.Prime → r ∣ m / 2 → r = 3 ∨ r % 3 = 1) →
    ¬ (∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ m = 2 * a ^ 2 + 4 * b ^ 2) →
    ∃ x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ,
      0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
      2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
      0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
      2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
      (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)

/-- Family `F5`: `m = 2 a^2 + 4 b^2` with `0 < a ≤ b` has the representations
`(0, a, 2 b, a)` and `(b, b, b - a, b + a)`. -/
theorem two_sq_le_two {m a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hm : m = 2 * a ^ 2 + 4 * b ^ 2) :
    ∃ x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ,
      0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
      2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
      0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
      2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
      (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂) := by
  refine ⟨0, a, 2 * b, a, 0, b, b, b - a, b + a, b - a, ha, Nat.zero_le _, ?_, ?_,
    by omega, le_rfl, ?_, ?_, ?_⟩
  · rw [hm]; ring
  · ring
  · rw [hm]; zify [hab]; ring
  · zify [hab]; ring
  · intro h
    simp only [Prod.mk.injEq] at h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a273021_c2_R1.H2 := by
  intro h1 h2 m hgt hsf hm4 c1 c2 c3
  by_cases c4 : ∀ r : ℕ, r.Prime → r ∣ m / 2 → r = 3 ∨ r % 3 = 1
  · exact h1 m hgt hsf hm4 c4
  by_cases c5 : ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ m = 2 * a ^ 2 + 4 * b ^ 2
  · obtain ⟨a, b, ha, hab, hm⟩ := c5
    exact two_sq_le_two ha hab hm
  · exact h2 m hgt hsf hm4 c1 c2 c3 c4 c5

end OMA.R_oeis_a273021_c2_R1_H2_R1
