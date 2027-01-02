-- corrects: mse-3566870
import Mathlib

/-!
# Minimal families in the union-closed sets conjecture

Source: https://math.stackexchange.com/questions/3566870

Carvalho and Machiavelo, *On supratopologies, normalized families and Frankl
conjecture*, arXiv:2408.11213, Definition 2.3 and Proposition 2.5, introduce
independence and give a reduction to independent families. We identify the
precise extra condition needed to recover the question's minimality even
when the empty set need not belong to the family.

We also formalize the three-pair reduction described by André Carvalho in
the discussion and locate the remaining step in the proposed induction.
Deleting any ground element preserves minimality and union closure and
strictly reduces the number of sets. Lifting Frankl's conclusion from the
smaller family in general is equivalent to the full conjecture.
-/

namespace OMA.S_mse_3566870_c2

variable {U : Type} [DecidableEq U]

def ground (F : Finset (Finset U)) : Finset U :=
  F.biUnion id

def unionClosed (F : Finset (Finset U)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def minimal (F : Finset (Finset U)) : Prop :=
  ∀ x ∈ ground F, ∃ S ∈ F, x ∈ S ∧ S.erase x ∈ F

def independent (F : Finset (Finset U)) : Prop :=
  ∀ x ∈ ground F, ∀ T ⊆ (ground F).erase x,
    (∃ S ∈ F, x ∉ S ∧ (S ∩ T).Nonempty) ∨
    (∃ S ∈ F, x ∈ S ∧ S ∩ T = ∅)

def delete (F : Finset (Finset U)) (x : U) : Finset (Finset U) :=
  F.image (fun S => S.erase x)

/-- Each pair is counted once, by its member containing x. -/
def pairs (F : Finset (Finset U)) (x : U) : Finset (Finset U) :=
  F.filter (fun S => x ∈ S ∧ S.erase x ∈ F)

def frankl (F : Finset (Finset U)) : Prop :=
  ∃ x ∈ ground F, F.card ≤ 2 * (F.filter (fun S => x ∈ S)).card

def conjecture : Prop :=
  ∀ {V : Type} [DecidableEq V] (F : Finset (Finset V)),
    unionClosed F → (ground F).Nonempty → frankl F

theorem main :
    (∀ {V : Type} [DecidableEq V] (F : Finset (Finset V)), unionClosed F →
      (minimal F ↔ independent F ∧ ∀ x ∈ ground F, ∃ S ∈ F, x ∉ S)) ∧
    (∀ {V : Type} [DecidableEq V] (F : Finset (Finset V)), unionClosed F →
      minimal F → ∀ x ∈ ground F, unionClosed (delete F x) ∧
        minimal (delete F x) ∧ (delete F x).card < F.card) ∧
    (conjecture ↔ ∀ {V : Type} [DecidableEq V] (F : Finset (Finset V)),
      unionClosed F → (ground F).Nonempty →
      (∀ x ∈ ground F, 3 ≤ (pairs F x).card) → frankl F) ∧
    (conjecture ↔ ∀ {V : Type} [DecidableEq V] (F : Finset (Finset V)),
      unionClosed F → minimal F → ∀ x ∈ ground F,
      (ground (delete F x)).Nonempty → frankl (delete F x) → frankl F) := by
  sorry

end OMA.S_mse_3566870_c2
