import OMAReductions.R_Green43_green_43_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Green43_green_43_R1_H2_R1_H2_R1

open Filter
open Classical in
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    N ^ (k - 1) ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card) ^ k

open Classical in

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    N ^ (k - 1) ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card) ^ k

open Classical in

theorem main : H1 → H2 → OMA.R_Green43_green_43_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Green43_green_43_R1_H2_R1_H2_R1
