import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1

/-!
Refine H2 at d = 604.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1_H2_R1

open Function Monoid
open Subgroup
open Subgroup

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 604 → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (n : I → ℕ)
      (J : Type) (_ : Finite J) (S : J → Type) (_ : ∀ j, Group (S j))
      (_ : ∀ j, Finite (S j)) (_ : ∀ j, IsSimpleGroup (S j))
      (p : G →* (∀ i, alternatingGroup (Fin (n i)))) (q : G →* (∀ j, S j)),
      (∀ i, 21 ≤ n i) ∧ (∀ j, commutator (S j) = ⊤) ∧
      (∀ j k, 21 ≤ k → ¬ Nonempty (S j ≃* alternatingGroup (Fin k))) ∧
      Surjective (p.prod q) ∧ ∀ K : Subgroup G, K.map (p.prod q) = ⊤ →
        (∃ v : Finset G, v.card ≤ d+d ∧ Subgroup.closure (v : Set G) = K) →
        ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

def H2 : Prop :=
  ∀ d : ℕ, 604 < d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (n : I → ℕ)
      (J : Type) (_ : Finite J) (S : J → Type) (_ : ∀ j, Group (S j))
      (_ : ∀ j, Finite (S j)) (_ : ∀ j, IsSimpleGroup (S j))
      (p : G →* (∀ i, alternatingGroup (Fin (n i)))) (q : G →* (∀ j, S j)),
      (∀ i, 21 ≤ n i) ∧ (∀ j, commutator (S j) = ⊤) ∧
      (∀ j k, 21 ≤ k → ¬ Nonempty (S j ≃* alternatingGroup (Fin k))) ∧
      Surjective (p.prod q) ∧ ∀ K : Subgroup G, K.map (p.prod q) = ⊤ →
        (∃ v : Finset G, v.card ≤ d+d ∧ Subgroup.closure (v : Set G) = K) →
        ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 604
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1_H2_R1
