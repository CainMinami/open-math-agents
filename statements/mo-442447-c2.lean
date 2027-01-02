-- corrects: mo-442447
import Mathlib

/-!
For https://mathoverflow.net/questions/442447 we identify the construction
with the formal concept lattice of the context (P, P, <). A formal concept
is a mutually derived extent and intent. Extents increase and intents decrease.
We include the empty extent as required by the fixed point definition.
Completeness is expressed by existence of arbitrary joins and meets.
-/
namespace OMA.S_mo_442447_c2

variable {P : Type} [PartialOrder P]

def up (X : Set P) : Set P := {y | ∀ x ∈ X, x < y}
def down (Y : Set P) : Set P := {x | ∀ y ∈ Y, x < y}

abbrev Bar (P : Type) [PartialOrder P] :=
  {X : Set P // IsLowerSet X ∧ down (up X) = X}

abbrev Concept (P : Type) [PartialOrder P] :=
  {c : Set P × OrderDual (Set P) //
    up c.1 = OrderDual.ofDual c.2 ∧ down (OrderDual.ofDual c.2) = c.1}

theorem main : ∀ (P : Type) [PartialOrder P],
    (∃ e : Bar P ≃o Concept P, ∀ X, (e X).val.1 = X.val) ∧
    (∀ S : Set (Bar P), ∃ J, IsLUB S J ∧
      J.val = down (up (⋃ X ∈ S, X.val))) ∧
    (∀ S : Set (Bar P), ∃ M, IsGLB S M ∧
      M.val = ⋂ X ∈ S, X.val) := by sorry

end OMA.S_mo_442447_c2
