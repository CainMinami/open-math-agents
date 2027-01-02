import OMAReductions.R_mo_194216_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_mo_194216_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → p % 4 = 1 → p % 48 ≠ 1 → 200000 ≤ p →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧ e * (2 * b * u - e) ∣ p + b

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → p % 4 = 1 → p % 48 ≠ 1 → 200000 ≤ p →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧ e * (2 * b * u - e) ∣ p + b

theorem main : H1 → H2 → OMA.R_mo_194216_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_194216_R1_H2_R1_H2_R1_H2_R1
