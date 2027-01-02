-- corrects: mo-341608
import Mathlib

namespace OMA.S_mo_341608_c2

/-! A compactness criterion for MathOverflow 341608.
A route records its endpoint and optional internal vertex. We allow a
zero-edge path at a vertex of A ∩ B. Stopping at the first B and avoiding
other sources internally loses no covering linkage. The criterion works
even in cyclic graphs when seeking paths with at most three vertices.
For finite out-degree, each source automatically has finitely many routes. -/

variable {V : Type}

def routes (E : V → V → Prop) (A B : Set V) (a : V) : Set (V × Option V) :=
  {p | p.1 ∈ B ∧ match p.2 with
    | none => p.1 = a ∨ (p.1 ∉ A ∧ E a p.1)
    | some m => p.1 ∉ A ∧ m ∉ A ∧ m ∉ B ∧ E a m ∧ E m p.1}

def vertices (a : V) (p : V × Option V) : Set V :=
  {a, p.1} ∪ {m | p.2 = some m}

def links (E : V → V → Prop) (A B : Set V) (S : Set A)
    (f : A → V × Option V) : Prop :=
  (∀ a ∈ S, f a ∈ routes E A B a.val) ∧
  S.Pairwise (fun a b => Disjoint (vertices a.val (f a)) (vertices b.val (f b)))

/-- Finite tests choose both endpoints and internal vertices independently
for each test. Values outside the tested set are unconstrained. -/
theorem main :
    ∀ {V : Type} (E : V → V → Prop) (A B : Set V),
      (∀ a : A, (routes E A B a.val).Finite) →
      ((∃ f, links E A B Set.univ f) ↔
       ∀ s : Finset A, ∃ f, links E A B (s : Set A) f) := by sorry

end OMA.S_mo_341608_c2
