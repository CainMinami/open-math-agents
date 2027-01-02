-- corrects: mo-381258
import Mathlib

/-!
Is there a clear inconsistency with this system that would interpret NF?, https://mathoverflow.net/questions/381258
Credit: @pankajarm
Partial answer: what Cantor's argument does and does not say about the system. A structure is a type M with a relation E x y
("x is in y"). Ceiling with lambda = kappa + 1 asks for a set F of Kuratowski pairs that is a bijection from A = V_kappa onto
the power set P of A. In any structure with sets A, P, F of this kind:
(1) the diagonal {x in A | x not in F(x)} is not a set, so this instance of separation must fail;
(2) if Pairing and Relative Complements hold, A has infinitely many elements.
(3) Without Relative Complements there is no conflict: the one-point structure with E total satisfies Extensionality, Pairing,
Set union, Power, Composition and Intersection relations and has such A, P, F; it violates Relative Complements.
Left open here: whether the full system is consistent, its relation to NF, and choice. Infinity and Stages are not modelled.
-/

namespace OMA.S_mo_381258_c2

variable {M : Type} (E : M → M → Prop)

/-- c = {a, b}. -/
def IsPair (c a b : M) : Prop := ∀ z, E z c ↔ z = a ∨ z = b

/-- p = {{a}, {a, b}}, the Kuratowski ordered pair. -/
def IsOPair (p a b : M) : Prop := ∃ u v, IsPair E u a a ∧ IsPair E v a b ∧ IsPair E p u v

/-- P is the power set of A. -/
def IsPower (P A : M) : Prop := ∀ z, E z P ↔ ∀ w, E w z → E w A

/-- The ordered pair (x, y) is an element of F. -/
def Maps (F x y : M) : Prop := ∃ p, E p F ∧ IsOPair E p x y

/-- The set F is a bijection from A onto B. -/
def IsBijection (F A B : M) : Prop :=
  (∀ x, E x A → ∃! y, E y B ∧ Maps E F x y) ∧ (∀ y, E y B → ∃! x, E x A ∧ Maps E F x y)

def Extensionality : Prop := ∀ X Y, (∀ z, E z X ↔ E z Y) → X = Y
def Pairing : Prop := ∀ a b, ∃ X, IsPair E X a b
def RelativeComplements : Prop := ∀ A B, ∃ C, ∀ x, E x C ↔ E x A ∧ ¬ E x B
def SetUnion : Prop := ∀ A, ∃ X, ∀ x, E x X ↔ ∃ y, E y A ∧ E x y
def Power : Prop := ∀ A, ∃ P, IsPower E P A

/-- Composition: {{q, s} | there is r with {q, r} in Q and {r, s} in S} is a set. -/
def Composition : Prop := ∀ Q S, ∃ R, ∀ c, E c R ↔
  ∃ q s r, IsPair E c q s ∧ (∃ d, IsPair E d q r ∧ E d Q) ∧ (∃ e, IsPair E e r s ∧ E e S)

/-- Intersection relations: {{a, b} | a, b in X have a common element} is a set. -/
def IntersectionRelations : Prop := ∀ X, ∃ I, ∀ c, E c I ↔
  ∃ a b, IsPair E c a b ∧ E a X ∧ E b X ∧ ∃ d, E d a ∧ E d b

theorem main :
    (∀ (M : Type) (E : M → M → Prop) (A P F : M), IsPower E P A → IsBijection E F A P →
      (¬ ∃ D, ∀ x, E x D ↔ E x A ∧ ∃ y, E y P ∧ Maps E F x y ∧ ¬ E x y) ∧
      (Pairing E → RelativeComplements E → {x | E x A}.Infinite)) ∧
    (∃ E : Unit → Unit → Prop, Extensionality E ∧ Pairing E ∧ SetUnion E ∧ Power E ∧
      Composition E ∧ IntersectionRelations E ∧
      (∃ A P F, IsPower E P A ∧ IsBijection E F A P) ∧ ¬ RelativeComplements E) := by sorry

end OMA.S_mo_381258_c2
