import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits the tail oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2 (m > 28) at m = 35. The finite part m ≤ 35 is settled by a
-- finite computation (filed as a separate step proof); the tail m > 35 keeps the open content.
namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H2 of oeis-a099119-c2.R1 (tail of R1.H2.R1.H2.R1.H2.R1) for the indices 28 < m ≤ 35. -/
def H1 : Prop :=
  ∀ m r c x : ℕ, 28 < m → m ≤ 35 → r ∣ m → r < m →
    c ∣ (m-1).factorial → Nat.Coprime r ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ r) →
    x ^ 2 = 4 * r * c + 1 → 2 * r ∣ x - 1 ∨ 2 * r ∣ x + 1

/-- H2 of oeis-a099119-c2.R1 (tail of R1.H2.R1.H2.R1.H2.R1) for the indices m > 35. -/
def H2 : Prop :=
  ∀ m r c x : ℕ, 35 < m → r ∣ m → r < m →
    c ∣ (m-1).factorial → Nat.Coprime r ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ r) →
    x ^ 2 = 4 * r * c + 1 → 2 * r ∣ x - 1 ∨ 2 * r ∣ x + 1

theorem main : H1 → H2 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m r c x hm hr hrm hc hcop hpq hx
  rcases le_or_gt m 35 with h | h
  · exact h1 m r c x hm h hr hrm hc hcop hpq hx
  · exact h2 m r c x h hr hrm hc hcop hpq hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1
