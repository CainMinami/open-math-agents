import OMAReductions.R_oeis_a353960_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 602.
-/

namespace OMA.R_oeis_a353960_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353960

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 602 → ¬m.Prime → 10 < m / m.divisors.card →
    ¬(∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

def H2 : Prop :=
  ∀ m : ℕ, 602 < m → ¬m.Prime → 10 < m / m.divisors.card →
    ¬(∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

theorem main : H1 → H2 → OMA.R_oeis_a353960_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 602
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a353960_R2_H2_R1_H2_R1_H2_R1
