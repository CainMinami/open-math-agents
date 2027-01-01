-- corrects: mo-132792
import Mathlib

/-!
Canonical parameters in imaginary sorts (MathOverflow 132792).

For each formula φ(x,y), add the sort of parameter tuples modulo
∀ x, φ(x,y) ↔ φ(x,y'). The projection π is a new function symbol.
Membership with a single imaginary parameter z is the two-sorted formula
∃ y, π(y) = z ∧ φ(x,y). Every automorphism lifts uniquely and fixes the
code precisely when it preserves the set. In an infinite pure equality
structure even a two-element set need not have a real tuple as code.
-/
namespace OMA.S_mo_132792_c2
open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
  {X Y : Type} (φ : L.Formula (X ⊕ Y))

def fiber (b : Y → M) : Set (X → M) :=
  {x | φ.Realize (Sum.elim x b)}

def sameFiber (M : Type) [L.Structure M] : Setoid (Y → M) :=
  Setoid.ker (fiber (M := M) φ)

abbrev Imag (M : Type) [L.Structure M] := Quotient (sameFiber φ M)

def code (b : Y → M) : Imag φ M := Quotient.mk _ b

def incidence (z : Imag φ M) (x : X → M) : Prop :=
  ∃ b, code φ b = z ∧ x ∈ fiber φ b

def preserves (D : Set (X → M)) (g : M → M) : Prop :=
  ∀ x, (g ∘ x ∈ D ↔ x ∈ D)

def pairFormula : FirstOrder.Language.empty.Formula (Unit ⊕ Bool) :=
  (Term.var (.inl ())).equal (Term.var (.inr false)) ⊔
  (Term.var (.inl ())).equal (Term.var (.inr true))

local instance : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure

def pairSet : Set (Unit → ℕ) := fiber pairFormula (fun t => if t then 1 else 0)

theorem main :
    (∀ (L : FirstOrder.Language.{0,0}) (M : Type) [L.Structure M]
        (X Y : Type) [Finite X] [Finite Y] (φ : L.Formula (X ⊕ Y)),
      (∀ b : Y → M, ∃! z : Imag φ M, ∀ x, incidence φ z x ↔ x ∈ fiber φ b) ∧
      (∀ g : M ≃[L] M, ∃! h : Equiv.Perm (Imag φ M),
        (∀ b, h (code φ b) = code φ (g ∘ b)) ∧
        (∀ b, h (code φ b) = code φ b ↔ preserves (fiber φ b) g))) ∧
    (¬ ∃ (n : ℕ) (a : Fin n → ℕ), ∀ g : Equiv.Perm ℕ,
      (∀ i, g (a i) = a i) ↔ preserves pairSet g) := by sorry

end OMA.S_mo_132792_c2
