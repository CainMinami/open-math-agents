import OMAReductions.R_OeisA401006_eventually_prime_R2_H1_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1

open OeisA401006

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → n % 2 = 1 → ∃ t : ℕ,
    ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → n % 2 = 1 → ∃ t : ℕ,
    ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q

theorem main : H1 → H2 → OMA.R_OeisA401006_eventually_prime_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1
