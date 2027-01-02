import OMAReductions.R_oeis_a391668_R1_H1_R1

/-!
Refine H2 at k = 604.
-/

namespace OMA.R_oeis_a391668_R1_H1_R1_H2_R1

open OMA.S_oeis_a391668

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 604 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1+ε)*Real.log n ∧
      ∀ j ∈ Finset.Icc (n+1) (n+k), ¬p ∣ j

def H2 : Prop :=
  ∀ k : ℕ, 604 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1+ε)*Real.log n ∧
      ∀ j ∈ Finset.Icc (n+1) (n+k), ¬p ∣ j

theorem main : H1 → H2 → OMA.R_oeis_a391668_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 604
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391668_R1_H1_R1_H2_R1
