import OMAStatements.S_arxiv_2410_19295_c2

-- Reduction arxiv-2410.19295-c2.R1 of Treewidth, Hadwiger Number, and Induced Minors
-- Credit: @adavidzh

namespace OMA.R_arxiv_2410_19295_c2_R1
open OMA.S_arxiv_2410_19295_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (C : GraphClass), Nonempty (GraphClass) → IsHereditary C →
      (∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ f (hadwiger G)) →
      ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ c * hadwiger G

/-- Second half. -/
def H2 : Prop :=
  ∀ (C : GraphClass), ¬ Nonempty (GraphClass) → IsHereditary C →
      (∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ f (hadwiger G)) →
      ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ c * hadwiger G

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2410_19295_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C
  by_cases hc : Nonempty (GraphClass)
  · exact @h1 C hc
  · exact @h2 C hc

end OMA.R_arxiv_2410_19295_c2_R1
