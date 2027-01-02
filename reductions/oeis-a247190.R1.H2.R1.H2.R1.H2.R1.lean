import OMAReductions.R_oeis_a247190_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a247190_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 5 < p → p%8 = 5 →
    (∀ x : ZMod p, x^2 ≠ 5) → (∀ x : ZMod p, x^3 - x ≠ 1) →
    (∀ i : ℕ, 2 ≤ i → i ≤ p-3 → i ≠ (p-1)/2 →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ p-3 ∧ j ≠ (p-1)/2 ∧ i ≠ j ∧
        i%2 = j%2 ∧ p ∣ i.factorial + j.factorial) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p-1 ∧ i.factorial % p = j.factorial % p

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 5 < p → p%8 = 5 →
    (∀ x : ZMod p, x^2 ≠ 5) → (∀ x : ZMod p, x^3 - x ≠ 1) →
    (∀ i : ℕ, 2 ≤ i → i ≤ p-3 → i ≠ (p-1)/2 →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ p-3 ∧ j ≠ (p-1)/2 ∧ i ≠ j ∧
        i%2 = j%2 ∧ p ∣ i.factorial + j.factorial) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p-1 ∧ i.factorial % p = j.factorial % p

theorem main : H1 → H2 → OMA.R_oeis_a247190_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247190_R1_H2_R1_H2_R1_H2_R1
