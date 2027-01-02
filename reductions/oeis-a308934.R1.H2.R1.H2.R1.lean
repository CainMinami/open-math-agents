import OMAReductions.R_oeis_a308934_R1_H2_R1

/-!
Refine H2 at n = 4000000000.
-/

namespace OMA.R_oeis_a308934_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000000000 < n → n ≤ 4000000000 → (4 ∣ n ∨ 9 ∣ n) →
    (4 ∣ n → n ≤ 8000000000) → (9 ∣ n → n ≤ 18000000000) →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 4000000000 < n → (4 ∣ n ∨ 9 ∣ n) →
    (4 ∣ n → n ≤ 8000000000) → (9 ∣ n → n ≤ 18000000000) →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

theorem main : H1 → H2 → OMA.R_oeis_a308934_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4000000000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a308934_R1_H2_R1_H2_R1
