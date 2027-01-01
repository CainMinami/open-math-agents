-- corrects: opg-subdivision-of-a-transitive-tournament-in-digraphs-with-large-outdegree
import Mathlib

/-! Adapted from shuowei30, https://github.com/shuowei30/Mader-Subdivision-Conjecture (Mader.lean), formalizing arXiv:2612.22664. -/

namespace OMA.S_opg_subdivision_of_a_transitive_tournament_in_digraphs_with_large_outdegree_c2

/- Follows records the consecutive arcs through a list of internal vertices.
HasTT requires simple paths with mutually disjoint interiors avoiding all branch vertices.
MinOut witnesses distinct out-neighbours by an injection at each vertex. -/
section

variable {V : Type}

def Follows (D : V → V → Prop) (x y : V) : List V → Prop
  | [] => D x y
  | z :: zs => D x z ∧ Follows D z y zs

def HasTT (D : V → V → Prop) (k : Nat) : Prop :=
  ∃ (b : Fin k → V) (L : Fin k × Fin k → List V),
    Function.Injective b ∧
    (∀ i j, i < j → Follows D (b i) (b j) (L (i,j)) ∧
      (b i :: (L (i,j) ++ [b j])).Nodup ∧ ∀ t, b t ∉ L (i,j)) ∧
    ∀ i j p q, i < j → p < q → (i,j) ≠ (p,q) →
      ∀ w, w ∈ L (i,j) → w ∉ L (p,q)

def MinOut (D : V → V → Prop) (d : Nat) : Prop :=
  ∀ x, ∃ f : Fin d → V, Function.Injective f ∧ ∀ i, D x (f i)

end

theorem main : ∀ k : ℕ, ∃ d : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V]
    (D : V → V → Prop), (∀ x, ¬ D x x) → MinOut D d → HasTT D k := by
  sorry

end OMA.S_opg_subdivision_of_a_transitive_tournament_in_digraphs_with_large_outdegree_c2
