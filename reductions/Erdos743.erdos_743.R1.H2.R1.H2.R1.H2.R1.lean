import OMAReductions.R_Erdos743_erdos_743_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 612.
-/

namespace OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Erdos743 Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 612 → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    IsEmpty (T n ≃g pathGraph n) →
    IsPacking n (Set.Icc 2 n) T

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    IsEmpty (T n ≃g pathGraph n) →
    IsPacking n (Set.Icc 2 n) T

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos743_erdos_743_R1_H2_R1_H2_R1_H2_R1
