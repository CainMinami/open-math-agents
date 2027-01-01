-- corrects: mo-470992
import Mathlib

/-!
The strengthened question at https://mathoverflow.net/questions/470992.

Use the separative forcing of nonempty subsets of X ordered by inclusion.
Its Boolean completion is Set X, with the conditions already all nonzero elements.
A point in p ∖ q gives a singleton strengthening of p incompatible with q.
Direct image under a surjection is a projection (lift a refinement by intersecting
its inverse image with the original condition). Singletons are dense, so every
generic is principal. Names below use pairs of singleton conditions and check
names for ground-model conditions. Thus their evaluations belong even to V.
-/

namespace OMA.S_mo_470992_c2

abbrev Cond (X : Type) := {s : Set X // s.Nonempty}

def project {X Y : Type} (f : X → Y) (p : Cond X) : Cond Y :=
  ⟨f '' p.val, p.property.image f⟩

def Generic {X : Type} (G : Set (Cond X)) : Prop :=
  G.Nonempty ∧ (∀ p ∈ G, ∀ q : Cond X, p ≤ q → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
  ∀ D : Set (Cond X), (∀ p, ∃ q ∈ D, q ≤ p) → ∃ q ∈ G, q ∈ D

def projected {X Y : Type} (f : X → Y) (G : Set (Cond X)) : Set (Cond Y) :=
  {q | ∃ p ∈ G, project f p ≤ q}

/-- At the singleton condition {x}, the name includes check(q) iff q contains f x. -/
def evalName {X Y : Type} (f : X → Y) (G : Set (Cond X)) : Set (Cond Y) :=
  {q | ∃ x : X, (⟨{x}, Set.singleton_nonempty x⟩ : Cond X) ∈ G ∧ f x ∈ q.val}

def forcesMem {X Y : Type} (p : Cond X) (q : Cond Y) (f : X → Y) : Prop :=
  ∀ G : Set (Cond X), Generic G → p ∈ G → q ∈ evalName f G

/-- Even requiring the witness name for g₁ to induce a complete embedding
does not suffice for the requested factorization. -/
theorem main : ∃ (p : Fin 3 → Bool) (q : Fin 4 → Fin 3)
    (u : Fin 3 → Bool) (v : Fin 4 → Fin 3)
    (i : CompleteLatticeHom (Set Bool) (Set (Fin 4)))
    (j : CompleteLatticeHom (Set Bool) (Set (Fin 3)))
    (h : CompleteLatticeHom (Set (Fin 3)) (Set (Fin 4))),
    Function.Surjective p ∧ Function.Surjective q ∧
    (∀ G, Generic G → Generic (evalName u G)) ∧
    (∀ G, Generic G → Generic (projected q G) ∧ Generic (evalName v G) ∧
      project p '' evalName v G ⊆ evalName u (projected q G)) ∧
    Function.Injective i ∧ Function.Injective j ∧ Function.Injective h ∧
    (∀ a : Cond Bool, i a.val = ⨆ b : Cond (Fin 4), ⨆ _ : project (p ∘ q) b ≤ a, b.val) ∧
    (∀ a : Cond Bool, j a.val = ⨆ b : Cond (Fin 3), ⨆ _ : forcesMem b a u, b.val) ∧
    (∀ a : Cond (Fin 3), h a.val = ⨆ b : Cond (Fin 4), ⨆ _ : forcesMem b a v, b.val) ∧
    ¬ ∃ k : CompleteLatticeHom (Set (Fin 3)) (Set (Fin 4)),
      Function.Injective k ∧ ∀ S, k (j S) = i S := by sorry

end OMA.S_mo_470992_c2
