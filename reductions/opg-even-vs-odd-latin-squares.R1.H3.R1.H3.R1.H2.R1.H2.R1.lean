import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → 66 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ (m + 2) ∧ q ∣ (m + 2)) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → 66 ≤ m + 1 → Even (m + 1) →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    ¬ IsPrimePow m → ¬ IsPrimePow (m + 2) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ (m + 2) ∧ q ∣ (m + 2)) →
    ∑ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤˣ,
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (A i j : ℤ)) *
        (Matrix.det (fun i j => (A i j : ℤ))) ^ (m + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H3_R1_H2_R1_H2_R1
