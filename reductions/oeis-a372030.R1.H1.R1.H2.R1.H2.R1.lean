import OMAReductions.R_oeis_a372030_R1_H1_R1_H2_R1

/-!
Refine H2 at v = 600.
-/

namespace OMA.R_oeis_a372030_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v : ℕ, 300 < v → v ≤ 600 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

def H2 : Prop :=
  ∀ v : ℕ, 600 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 v hlo
  by_cases h : v ≤ 600
  · exact h1 v hlo h
  · exact h2 v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a372030_R1_H1_R1_H2_R1_H2_R1
