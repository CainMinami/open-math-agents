-- corrects: mo-458178
import Mathlib

namespace OMA.S_mo_458178_c2

/-!
MathOverflow 458178. Extensional semantics of the unit and empty types.
An ordered Tarski hierarchy has a code for the lower code type upstairs.
We work with the fragment of the decoding operations used by these rules.
A sequent is interpreted by a function, dependent terms by sections, and
comparison of types by equivalence, without identifying their codes or
asserting judgmental equality. Cumulative re-encoding is treated separately.
-/

/-- Every family over unit has sections classified by evaluation at star,
and every family over the empty type has exactly one section. -/
def Boundary (T B : Type 1) (star : T) : Prop :=
  (∀ F : T → Type 2, Function.Bijective (fun s : (x : T) → F x => s star)) ∧
  (∀ F : B → Type 2, ∃! s : (x : B) → F x, True)

/-- As types, universe codes admit a unique map to unit and none to
empty. Maps out of unit distinguish at least two codes. -/
def CodeRelations (C : Type 2) (T B : Type 1) : Prop :=
  (∃! f : C → T, True) ∧ IsEmpty (C → B) ∧ Nontrivial (T → C)

theorem main :
    ∀ (U : Type 1) (V : Type 2) (El : U → Type) (Dec : V → Type 1)
      (small : V) (_ : Dec small ≃ U)
      (t b : U) (t' b' : V)
      (star : El t) (point : Dec t'),
      (∀ x : El t, x = star) → (∀ x : Dec t', x = point) →
      (El b → False) → (Dec b' → False) →
      Boundary (ULift.{1} (El t)) (ULift.{1} (El b)) ⟨star⟩ ∧
      Boundary (Dec t') (Dec b') point ∧
      Nonempty (El t ≃ Dec t') ∧ Nonempty (El b ≃ Dec b') ∧
      IsEmpty (El t → Dec b') ∧ IsEmpty (Dec t' → El b) ∧
      CodeRelations (ULift.{2} (Dec small)) (Dec t') (Dec b') ∧
      CodeRelations V (ULift.{1} (El t)) (ULift.{1} (El b)) ∧
      (∀ liftCode : U → V, (∀ a, El a ≃ Dec (liftCode a)) →
        Nonempty (Dec (liftCode t) ≃ Dec t') ∧
        Nonempty (Dec (liftCode b) ≃ Dec b') ∧
        liftCode t ≠ b' ∧ liftCode b ≠ t') := by sorry

end OMA.S_mo_458178_c2
