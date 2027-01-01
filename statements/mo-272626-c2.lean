-- corrects: mo-272626
import Mathlib

namespace OMA.S_mo_272626_c2

/-! Each cluster label names a hyperedge. The two vertex classes are retained
when using the incidence representation, even for repeated clusters. -/
def encode {V I : Type} (C : I → Set V) : SimpleGraph (V ⊕ I) where
  Adj u v := match u, v with
    | .inl x, .inr i => x ∈ C i
    | .inr i, .inl x => x ∈ C i
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> exact fun h => h
  loopless := by constructor; intro u; cases u <;> exact id

def decode {V I : Type} (G : SimpleGraph (V ⊕ I)) : I → Set V :=
  fun i => {x | G.Adj (.inl x) (.inr i)}

def across {V I : Type} (G : SimpleGraph (V ⊕ I)) : Prop :=
  (∀ x y, ¬ G.Adj (.inl x) (.inl y)) ∧ (∀ i j, ¬ G.Adj (.inr i) (.inr j))

def expand {V : Type} (H : Set (Set V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e
  symm := by
    constructor
    rintro x y ⟨h, e, he, hx, hy⟩
    exact ⟨h.symm, e, he, hy, hx⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cliques {V : Type} (G : SimpleGraph V) : Set (Set V) :=
  {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y}

def maximalClusters {V : Type} (G : SimpleGraph V) : Set (Set V) :=
  {s | s ∈ cliques G ∧ ∀ t ∈ cliques G, s ⊆ t → s = t}

/-! Clique expansion recovers the unlabelled family for nonempty,
inclusion-incomparable edges if every nonempty clique lies in an edge.
A single triple and its three pairs give identical ordinary graphs. -/
theorem main :
    (∀ (V I : Type) (C : I → Set V), across (encode C) ∧ decode (encode C) = C) ∧
    (∀ (V I : Type) (G : SimpleGraph (V ⊕ I)), across G → encode (decode G) = G) ∧
    (∀ (V : Type) (H : Set (Set V)),
      (∀ e ∈ H, Set.Nonempty e) →
      (∀ e ∈ H, ∀ f ∈ H, e ⊆ f → e = f) →
      (∀ s ∈ cliques (expand H), ∃ e ∈ H, s ⊆ e) →
      maximalClusters (expand H) = H) ∧
    (let T : Set (Set (Fin 3)) := {Set.univ}
     let P : Set (Set (Fin 3)) := {s | ∃ x y, x ≠ y ∧ s = {x, y}}
     T ≠ P ∧ expand T = expand P) := by sorry

end OMA.S_mo_272626_c2
