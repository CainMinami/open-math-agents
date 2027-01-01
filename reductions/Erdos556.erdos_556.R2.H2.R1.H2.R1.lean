import OMAReductions.R_Erdos556_erdos_556_R2_H2_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_Erdos556_erdos_556_R2_H2_R1_H2_R1

open SimpleGraph
open SimpleGraph
open scoped SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → ∀ A B : SimpleGraph (Fin (4 * n - 3)),
    Maximal (fun G => ¬ cycleGraph n ⊑ G) A →
    Maximal (fun G => ¬ cycleGraph n ⊑ G) B →
    cycleGraph (n - 1) ⊑ A →
    A.IndepSetFree (2 * n - 1) → B.IndepSetFree (2 * n - 1) →
    cycleGraph n ⊑ (A ⊔ B)ᶜ

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → ∀ A B : SimpleGraph (Fin (4 * n - 3)),
    Maximal (fun G => ¬ cycleGraph n ⊑ G) A →
    Maximal (fun G => ¬ cycleGraph n ⊑ G) B →
    cycleGraph (n - 1) ⊑ A →
    A.IndepSetFree (2 * n - 1) → B.IndepSetFree (2 * n - 1) →
    cycleGraph n ⊑ (A ⊔ B)ᶜ

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos556_erdos_556_R2_H2_R1_H2_R1
