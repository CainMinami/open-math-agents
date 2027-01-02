import OMAReductions.R_oeis_a234308_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 720.
-/

namespace OMA.R_oeis_a234308_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 360 < n → n ≤ 720 → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 720 < n → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 720
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234308_R1_H3_R1_H2_R1_H2_R1
