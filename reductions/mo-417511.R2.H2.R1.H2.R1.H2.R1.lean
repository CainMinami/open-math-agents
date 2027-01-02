import OMAReductions.R_mo_417511_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_mo_417511_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

theorem main : H1 → H2 → OMA.R_mo_417511_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_417511_R2_H2_R1_H2_R1_H2_R1
