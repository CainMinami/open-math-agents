import OMAReductions.R_oeis_a277439_R1_H2_R1

/-!
Refine H2 at n = 12.
-/

namespace OMA.R_oeis_a277439_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a277439

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 12 → (∀ m p : ℕ, (m = n-1 ∨ m = n+1) → ¬ m.Prime →
      p.Prime → p ∣ m → p^2 < n+1) →
    (∃ k p : ℕ, 1 < k ∧ p.Prime ∧ (n = k*p+1 ∨ n+1 = k*p) ∧ k+2 < 2*p) →
    (∀ k p : ℕ, 1 < k → p.Prime → (n = k*p+1 ∨ n+1 = k*p) → k+2 < 2*p →
      ∃ m K q : ℕ, m + k*p = 2*n ∧ Odd k ∧ (K+1 = k ∨ k+1 = K) ∧
        3 ≤ q ∧ q ∣ K ∧ q ∣ m ∧ p+q ≤ K+2) →
    c n ≠ (n : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 12 < n → (∀ m p : ℕ, (m = n-1 ∨ m = n+1) → ¬ m.Prime →
      p.Prime → p ∣ m → p^2 < n+1) →
    (∃ k p : ℕ, 1 < k ∧ p.Prime ∧ (n = k*p+1 ∨ n+1 = k*p) ∧ k+2 < 2*p) →
    (∀ k p : ℕ, 1 < k → p.Prime → (n = k*p+1 ∨ n+1 = k*p) → k+2 < 2*p →
      ∃ m K q : ℕ, m + k*p = 2*n ∧ Odd k ∧ (K+1 = k ∨ k+1 = K) ∧
        3 ≤ q ∧ q ∣ K ∧ q ∣ m ∧ p+q ≤ K+2) →
    c n ≠ (n : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a277439_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a277439_R1_H2_R1_H2_R1
