import OMAReductions.R_oeis_a256555_R1_H2_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_oeis_a256555_R1_H2_R1_H2_R1

open OMA.S_oeis_a256555

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → ∀ n : ℕ, 0 < n → (30 < m ∨ 100 < n) →
    n ≠ 1 → n ≠ 3 → n ∉ S m → (n = 2 ∨ n - 1 ∉ S m) →
    ∃ u v : ℕ, u ∈ S m ∧ v ∈ S m ∧ u ≠ v ∧ u + v = n

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → ∀ n : ℕ, 0 < n → (30 < m ∨ 100 < n) →
    n ≠ 1 → n ≠ 3 → n ∉ S m → (n = 2 ∨ n - 1 ∉ S m) →
    ∃ u v : ℕ, u ∈ S m ∧ v ∈ S m ∧ u ≠ v ∧ u + v = n

theorem main : H1 → H2 → OMA.R_oeis_a256555_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a256555_R1_H2_R1_H2_R1
