import OMAReductions.R_oeis_a252593_R1_H2_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_oeis_a252593_R1_H2_R1_H2_R1

open OMA.S_oeis_a252593

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 600 → d < 477 → ∀ (c : ℕ → ℚ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ d ≤ n ∧
    (a n : ℚ) ≠ ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)

def H2 : Prop :=
  ∀ d : ℕ, 600 < d → d < 477 → ∀ (c : ℕ → ℚ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ d ≤ n ∧
    (a n : ℚ) ≠ ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a252593_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 600
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a252593_R1_H2_R1_H2_R1
