import OMAReductions.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 710.
-/

namespace OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 355 < m → m ≤ 710 → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 710 < m → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

theorem main : H1 → H2 → OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 710
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a110673_R2_H2_R1_H2_R1_H2_R1_H2_R1
