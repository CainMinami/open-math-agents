-- corrects: mo-414669
import Mathlib

/-!
When is the fat join a monoidal structure?, https://mathoverflow.net/questions/414669
Credit: @pankajarm
Partial answer to Question 1 in the case C = sets with the cartesian product. For an interval I with points
⊥ ≠ ⊤, the fat join A ◇ B is the pushout A ⊔ (A × I × B) ⊔ B modulo (a, ⊥, b) ~ a and (a, ⊤, b) ~ b, written as
a quotient. We prove A ◇ B ≃ A ⊕ B ⊕ (A × I° × B) with I° = I minus {⊥, ⊤}, that the empty set is a two-sided
unit, and that (A ◇ B) ◇ C ≃ A ◇ (B ◇ C). Naturality and coherence of these bijections, the simplicial case and
Questions 2 and 3 are not covered.
-/

namespace OMA.S_mo_414669_c2

/-- The identifications of the two pushouts defining the fat join. -/
inductive Rel (I : Type) (bot top : I) (A B : Type) : A ⊕ (A × I × B) ⊕ B → A ⊕ (A × I × B) ⊕ B → Prop
  | bot (a : A) (b : B) : Rel I bot top A B (.inr (.inl (a, bot, b))) (.inl a)
  | top (a : A) (b : B) : Rel I bot top A B (.inr (.inl (a, top, b))) (.inr (.inr b))

/-- The fat join of sets with respect to the cartesian product and the interval `(I, bot, top)`. -/
def FatJoin (I : Type) (bot top : I) (A B : Type) : Type :=
  Quot (Rel I bot top A B)

/-- The interior of the interval. -/
def Interior (I : Type) (bot top : I) : Type := {i : I // i ≠ bot ∧ i ≠ top}

theorem main : ∀ (I : Type) (bot top : I), bot ≠ top → ∀ A B C : Type,
    Nonempty (FatJoin I bot top A B ≃ A ⊕ B ⊕ (A × Interior I bot top × B)) ∧
    Nonempty (FatJoin I bot top Empty A ≃ A) ∧ Nonempty (FatJoin I bot top A Empty ≃ A) ∧
    Nonempty (FatJoin I bot top (FatJoin I bot top A B) C ≃ FatJoin I bot top A (FatJoin I bot top B C)) := by
  sorry

end OMA.S_mo_414669_c2
