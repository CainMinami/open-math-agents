import OMAReductions.R_mse_2045783_R2_H2_R1_H1_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_mse_2045783_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → Odd n → 3 ∣ n → n % 9 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → Odd n → 3 ∣ n → n % 9 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

theorem main : H1 → H2 → OMA.R_mse_2045783_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mse_2045783_R2_H2_R1_H1_R1_H2_R1
