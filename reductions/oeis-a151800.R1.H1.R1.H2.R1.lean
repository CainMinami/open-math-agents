import OMAReductions.R_oeis_a151800_R1_H1_R1

/-!
Refine H2 at p = 610.
-/

namespace OMA.R_oeis_a151800_R1_H1_R1_H2_R1

open OMA.S_oeis_a151800

def H1 : Prop :=
  ∀ p : ℕ, 305 < p → p ≤ 610 → p.Prime →
    (∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) →
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p

def H2 : Prop :=
  ∀ p : ℕ, 610 < p → p.Prime →
    (∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) →
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p

theorem main : H1 → H2 → OMA.R_oeis_a151800_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 610
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a151800_R1_H1_R1_H2_R1
