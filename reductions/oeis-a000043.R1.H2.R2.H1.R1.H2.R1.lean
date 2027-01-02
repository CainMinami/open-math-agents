import OMAReductions.R_oeis_a000043_R1_H2_R2_H1_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → ¬ k.Prime → k ∣ 2^k - 2 →
    (Odd k ∨ k % 12 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ k → 2^(p-1) ≡ 1 [MOD p^2]) →
    (¬ ∃ t : ℕ, k-1 = 2^t) →
    ¬ ((k-1) ^ (2^k - 2) ≡ 1 [MOD 2^k - 1])

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → ¬ k.Prime → k ∣ 2^k - 2 →
    (Odd k ∨ k % 12 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ k → 2^(p-1) ≡ 1 [MOD p^2]) →
    (¬ ∃ t : ℕ, k-1 = 2^t) →
    ¬ ((k-1) ^ (2^k - 2) ≡ 1 [MOD 2^k - 1])

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1
