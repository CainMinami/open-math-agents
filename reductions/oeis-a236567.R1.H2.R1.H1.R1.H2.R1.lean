import OMAReductions.R_oeis_a236567_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_oeis_a236567_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s^2 + (p+1)/2) →
    (¬ ∃ j s : ℕ, 2^j < s^2 ∧ n = s^2 + 3*2^j) →
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (k + Nat.totient (n-k)/2)

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s^2 + (p+1)/2) →
    (¬ ∃ j s : ℕ, 2^j < s^2 ∧ n = s^2 + 3*2^j) →
    ∃ k : ℕ, 0 < k ∧ k < n-2 ∧ IsSquare (k + Nat.totient (n-k)/2)

theorem main : H1 → H2 → OMA.R_oeis_a236567_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236567_R1_H2_R1_H1_R1_H2_R1
