import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (604, 1208] at d = 906.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Function Monoid
open Subgroup
open Subgroup

def H1 : Prop :=
  ∀ d : ℕ, 604 < d → d ≤ 906 → ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
    ∀ (G : Type) [Group G] [Finite G],
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ (J : Type) [Finite J] (S : J → Type) [∀ j, Group (S j)]
      [∀ j, Finite (S j)] [∀ j, IsSimpleGroup (S j)],
    (∀ j, commutator (S j) = ⊤) →
    (∀ j n, 21 ≤ n → ¬ Nonempty (S j ≃* alternatingGroup (Fin n))) →
    ∀ q : G →* (∀ j, S j), Surjective q → q.ker ≤ frattini G →
      ∃ f : P →* G, Surjective f

def H2 : Prop :=
  ∀ d : ℕ, 906 < d → d ≤ 1208 → ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
    ∀ (G : Type) [Group G] [Finite G],
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ (J : Type) [Finite J] (S : J → Type) [∀ j, Group (S j)]
      [∀ j, Finite (S j)] [∀ j, IsSimpleGroup (S j)],
    (∀ j, commutator (S j) = ⊤) →
    (∀ j n, 21 ≤ n → ¬ Nonempty (S j ≃* alternatingGroup (Fin n))) →
    ∀ q : G →* (∀ j, S j), Surjective q → q.ker ≤ frattini G →
      ∃ f : P →* G, Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 906
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H1_R1
