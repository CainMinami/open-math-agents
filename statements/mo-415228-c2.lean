-- corrects: mo-415228
import Mathlib

/-!
The arithmetical hierarchy case of MathOverflow 415228. We use the
primitive recursive matrix convention (level zero), one number per
block, and extensional classes of predicates. Products retain all free
variables. At each successor we project the complement of a predicate
from the preceding level, so the dual classes are obtained by negation.
The difference characterization is due to Emil Jeřábek in the comments.
-/
namespace OMA.S_mo_415228_c2

def level (Q : (ℕ → Prop) → Prop) :
    ℕ → {α : Type} → [Primcodable α] → (α → Prop) → Prop
  | 0, _, _, P => PrimrecPred P
  | n+1, α, _, P => ∃ R : α × ℕ → Prop, level Q n R ∧
      ∀ x, P x ↔ Q (fun y => ¬ R (x,y))


def delta (n : ℕ) : Set (ℕ → Prop) :=
  {P | level (fun p => ∃ y, p y) n P ∧ level (fun p => ∃ y, p y) n (fun x => ¬ P x)}

def uniqueClass (n : ℕ) : Set (ℕ → Prop) :=
  {P | level (fun p => ∃! y, p y) n P}

theorem main :
    ∀ n : ℕ, (∀ P : ℕ → Prop, P ∈ uniqueClass n ↔
      ∃ A B : ℕ → Prop, level (fun p => ∃ y, p y) n A ∧
        level (fun p => ∃ y, p y) n B ∧ ∀ x, P x ↔ A x ∧ ¬ B x) ∧
      delta n ⊂ uniqueClass (n+1) ∧ uniqueClass (n+1) ⊂ delta (n+2) := by sorry

end OMA.S_mo_415228_c2
