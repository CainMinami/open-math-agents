import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1

/-!
Refine H2 at r = 800.
-/

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 400 < r → r ≤ 800 → (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r + 1 ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t)

def H2 : Prop :=
  ∀ r : ℕ, 800 < r → (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r + 1 ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t)

theorem main : H1 → H2 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 800
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2_H2_R1_H2_R1
