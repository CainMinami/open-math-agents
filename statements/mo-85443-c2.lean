-- corrects: mo-85443
import Mathlib

/-!
A cohomological criterion for MathOverflow 85443.
K lists the nonempty simplices. Degree d+1 is arbitrary. Chains have finite
support even for infinite complexes. The target of the boundary is embedded
in the full coordinate space by padding with zeros. Linear functionals on
this space restrict to ordinary cochains, and every cochain extends to it
by vector space extension.
-/
namespace OMA.S_mo_85443_c2
noncomputable section

abbrev F := ZMod 2
abbrev Chains (E : Type) := E →₀ F
abbrev Faces {V : Type} (K : Set (Finset V)) (n : ℕ) :=
  {s : Finset V // s ∈ K ∧ s.card = n + 1}

open Classical in
def boundary {V : Type} (K : Set (Finset V)) (d : ℕ) :
    Chains (Faces K (d+1)) →ₗ[F] (Faces K d → F) :=
  Finsupp.linearCombination F (fun s t => if t.val ⊆ s.val then 1 else 0)

/-- A set is independent iff it supports no nonzero relation. -/
def Indep {E R : Type} (A : Chains E →ₗ[F] (R → F)) (S : Set E) : Prop :=
  ∀ x, (↑x.support : Set E) ⊆ S → A x = 0 → x = 0

open Classical in
def incidence {E I : Type} (a b : E → I) : Chains E →ₗ[F] (I → F) :=
  Finsupp.linearCombination F (fun e i => if i = a e ∨ i = b e then 1 else 0)

/-- Edges are labelled by the ground set. Loopless graphs suffice since
each positive-dimensional simplex has nonzero boundary. -/
def Graphic {E R : Type} (A : Chains E →ₗ[F] (R → F)) : Prop :=
  ∃ (I : Type) (a b : E → I), (∀ e, a e ≠ b e) ∧
    ∀ S, Indep A S ↔ Indep (incidence a b) S

/-- The d-cochains separate boundaries and their coboundary supports
cover each (d+1)-simplex with multiplicity exactly two. -/
def CochainCriterion {V : Type} (K : Set (Finset V)) (d : ℕ) : Prop :=
  ∃ (I : Type) (c : I → ((Faces K d → F) →ₗ[F] F)),
    (∀ x, (∀ i, c i (boundary K d x) = 0) → boundary K d x = 0) ∧
    ∀ e, ∃ i j : I, i ≠ j ∧ ∀ k,
      c k (boundary K d (Finsupp.single e 1)) ≠ 0 ↔ k = i ∨ k = j

theorem main : ∀ (V : Type) (K : Set (Finset V)),
    (∀ s ∈ K, s.Nonempty) →
    (∀ s ∈ K, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ K) →
    ∀ d : ℕ, Graphic (boundary K d) ↔ CochainCriterion K d := by sorry

end
end OMA.S_mo_85443_c2
