import OMAReductions.R_oeis_a285331_R1_H2_R1

/-!
Refine H2 at m = 62.
-/

namespace OMA.R_oeis_a285331_R1_H2_R1_H2_R1

open OMA.S_oeis_a285331

def H1 : Prop :=
  ∀ m : ℕ, 31 < m → m ≤ 62 → Squarefree m →
    (¬ ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m) → m ∈ Set.range A285332

def H2 : Prop :=
  ∀ m : ℕ, 62 < m → Squarefree m →
    (¬ ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m) → m ∈ Set.range A285332

theorem main : H1 → H2 → OMA.R_oeis_a285331_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 62
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285331_R1_H2_R1_H2_R1
