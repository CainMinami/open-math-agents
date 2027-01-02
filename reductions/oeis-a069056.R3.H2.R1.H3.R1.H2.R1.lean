import OMAReductions.R_oeis_a069056_R3_H2_R1_H3_R1

/-!
Refine H2 at l = 600.
-/

namespace OMA.R_oeis_a069056_R3_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ l : ℕ, 300 < l → l ≤ 600 → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

def H2 : Prop :=
  ∀ l : ℕ, 600 < l → l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → l ∈ P →
    (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ l - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 l hlo
  by_cases h : l ≤ 600
  · exact h1 l hlo h
  · exact h2 l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069056_R3_H2_R1_H3_R1_H2_R1
