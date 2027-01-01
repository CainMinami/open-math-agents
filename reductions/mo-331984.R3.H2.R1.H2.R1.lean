import OMAReductions.R_mo_331984_R3_H2_R1

/-!
Refine H2 at u = 65546.
-/

namespace OMA.R_mo_331984_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u : ℕ, 32773 < u → u ≤ 65546 → u % 2 = 1 → ¬ 3 ∣ u → u % 4 = 1 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → u ≠ p ^ k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → u ≠ p + q - 1) →
    ∃ x : ℕ, x - x.totient = u

def H2 : Prop :=
  ∀ u : ℕ, 65546 < u → u % 2 = 1 → ¬ 3 ∣ u → u % 4 = 1 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → u ≠ p + 2) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → u ≠ p ^ k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → u ≠ p + q - 1) →
    ∃ x : ℕ, x - x.totient = u

theorem main : H1 → H2 → OMA.R_mo_331984_R3_H2_R1.H2 := by
  intro h1 h2 u hlo
  by_cases h : u ≤ 65546
  · exact h1 u hlo h
  · exact h2 u (Nat.lt_of_not_ge h)

end OMA.R_mo_331984_R3_H2_R1_H2_R1
