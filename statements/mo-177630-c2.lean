-- corrects: mo-177630
import Mathlib

/-!
MathOverflow 177630. We give an algebraic characterization in terms of the
right translations and their point stabilizers. We interpret freeness by the
universal mapping property among normalized algebras, and induction as full
structural induction. Quasi-identities allow arbitrary finite lists of
equational premises, including none (identities), in the original signature.
-/
namespace OMA.S_mo_177630_c2

def Adjunction {X : Type} (a : X → X → X) : Prop :=
  (∀ x y, a (a x y) y = a x y) ∧
  (∀ x y z, a (a x y) z = a (a x z) y) ∧
  (∀ x y z, a (a x y) z = a x y → a x z = x ∨ z = y)

def Translations {X : Type} (a : X → X → X) : Prop :=
  let R := fun y x => a x y
  let fixed := fun x => {z | R z x = x}
  (∀ y, R y ∘ R y = R y) ∧
  (∀ y z, Function.Commute (R y) (R z)) ∧
  (∀ x y, fixed (R y x) = insert y (fixed x))

structure Alg where
  X : Type
  e : X
  a : X → X → X

def Normal (A : Alg) : Prop :=
  Adjunction A.a ∧ ∀ x, A.a A.e x ≠ x

def FreeOn (A : Alg) (S : Type) (i : S → A.X) : Prop :=
  ∀ B : Alg, Normal B → ∀ f : S → B.X, ∃! h : A.X → B.X,
    h A.e = B.e ∧ (∀ x y, h (A.a x y) = B.a (h x) (h y)) ∧ ∀ s, h (i s) = f s

def Induction (A : Alg) : Prop :=
  ∀ P : A.X → Prop, P A.e → (∀ x y, P x → P y → P (A.a x y)) → ∀ x, P x

inductive Term where
  | var (n : ℕ)
  | zero
  | adj (s t : Term)

def eval (A : Alg) (v : ℕ → A.X) : Term → A.X
  | .var n => v n
  | .zero => A.e
  | .adj s t => A.a (eval A v s) (eval A v t)

structure Clause where
  n : ℕ
  hyp : Fin n → Term × Term
  concl : Term × Term

def Holds (A : Alg) (q : Clause) : Prop :=
  ∀ v : ℕ → A.X, (∀ j, eval A v (q.hyp j).1 = eval A v (q.hyp j).2) →
    eval A v q.concl.1 = eval A v q.concl.2

theorem main :
    (∀ (X : Type) (a : X → X → X), Adjunction a ↔ Translations a) ∧
    (∃ A : Alg, Normal A ∧ ∀ (S : Type) (i : S → A.X), ¬ FreeOn A S i) ∧
    ¬ (∃ T : Set Clause, ∀ A : Alg, Normal A →
      (Induction A ↔ ∀ q ∈ T, Holds A q)) := by sorry

end OMA.S_mo_177630_c2
