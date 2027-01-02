import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → Even n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → Even n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1
