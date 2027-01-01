-- corrects: mo-228113
import Mathlib

/-!
MathOverflow 228113. A finite two-sorted example from the model theory of
set-theoretic mereology with singletons (Hamkins and Kikuchi, arXiv:1601.06593).
Use the Boolean algebra of classes, with a sort indexing its ideal of sets
and also indexing its atoms. The two indexings are different.

We give the first-order axioms directly by their satisfaction clauses.
X and C are the two domains. All auxiliary predicates below are abbreviations
to be expanded, with no quantification over arbitrary subsets or functions in
the axioms. In particular graphs range only over the class sort.
Consistency is expressed semantically by existence of a model.
-/
namespace OMA.S_mo_228113_c2

variable {X C : Type} (r : X → C → Prop) (j : X → C) (p : X → X → X)

def PairSet (a b d : X) : Prop :=
  ∀ x, r x (j d) ↔ x = a ∨ x = b

def Sub (a b : X) : Prop := ∀ x, r x (j a) → r x (j b)

def TransSet (a : X) : Prop := ∀ x, r x (j a) → Sub r j x a

def InductiveSet (a : X) : Prop :=
  (∃ e, r e (j a) ∧ ∀ x, ¬ r x (j e)) ∧
  ∀ x, r x (j a) → ∃ y, r y (j a) ∧ ∀ z, r z (j y) ↔ r z (j x) ∨ z = x

def MapOn (g : C) (a : X) : Prop :=
  ∀ x, r x (j a) → ∃! y, r (p x y) g

/-- An uncountable regular strong limit ordinal. Regularity is boundedness
of every map from a smaller ordinal. This also forces initiality.
Strong limit excludes injections into each smaller ordinal's power set. -/
def Inaccessible (k : X) : Prop :=
  TransSet r j k ∧ (∀ a, r a (j k) → TransSet r j a) ∧
  (∃ a, r a (j k) ∧ InductiveSet r j a) ∧
  (∀ a, r a (j k) → ∀ g, MapOn r j p g a →
    (∀ x y, r x (j a) → r (p x y) g → r y (j k)) →
    ∃ b, r b (j k) ∧ ∀ x y, r x (j a) → r (p x y) g → r y (j b)) ∧
  ∀ a, r a (j k) → ∀ g, MapOn r j p g k →
    (∀ x y, r x (j k) → r (p x y) g → Sub r j y a) →
    ∃ x y z, r x (j k) ∧ r y (j k) ∧ x ≠ y ∧ r (p x z) g ∧ r (p y z) g

/-- Finite elementary class existence basis. Tuples are left nested.
We include converse, both triple permutations and restriction to sets. -/
structure Classes : Prop where
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  inter : ∀ a b, ∃ d, ∀ x, r x d ↔ r x a ∧ r x b
  compl : ∀ a, ∃ d, ∀ x, r x d ↔ ¬ r x a
  membership : ∃ d, ∀ x y, r (p x y) d ↔ r x (j y)
  diagonal : ∃ d, ∀ x y, r (p x y) d ↔ x = y
  product : ∀ a, ∃ d, ∀ x y, r (p x y) d ↔ r x a
  domain : ∀ a, ∃ d, ∀ x, r x d ↔ ∃ y, r (p x y) a
  converse : ∀ a, ∃ d, ∀ x y, r (p x y) d ↔ r (p y x) a
  cycle : ∀ a, ∃ d, ∀ x y z, r (p (p x y) z) d ↔ r (p (p y z) x) a
  swap : ∀ a, ∃ d, ∀ x y z, r (p (p x y) z) d ↔ r (p (p x z) y) a
  restrict : ∀ a b, ∃ d, ∀ x, r x (j d) ↔ r x (j a) ∧ r x b

/-- Two-sorted NBG with global choice, Kuratowski pairing and a strongly
inaccessible cardinal. The map j regards a set as a class. -/
structure NBGInacc : Prop extends Classes r j p where
  inj : Function.Injective j
  pair : ∀ a b, ∃ d, PairSet r j a b d
  ordered : ∀ a b, ∃ u v, PairSet r j a a u ∧ PairSet r j a b v ∧ PairSet r j u v (p a b)
  union : ∀ a, ∃ b, ∀ x, r x (j b) ↔ ∃ y, r y (j a) ∧ r x (j y)
  power : ∀ a, ∃ b, ∀ x, r x (j b) ↔ Sub r j x a
  infinity : ∃ a, InductiveSet r j a
  foundation : ∀ a, (∃ x, r x (j a)) →
    ∃ y, r y (j a) ∧ ∀ z, r z (j y) → ¬ r z (j a)
  replacement : ∀ a g, MapOn r j p g a →
    ∃ b, ∀ y, r y (j b) ↔ ∃ x, r x (j a) ∧ r (p x y) g
  choice : ∃ g, ∀ a, (∃ x, r x (j a)) →
    (∃! y, r (p a y) g) ∧ ∀ y, r (p a y) g → r y (j a)
  large : ∃ k, Inaccessible r j p k

/-- Boolean signature in the meet, complement, zero basis, expanded by
an enumeration of the atoms. -/
structure Ops (X C : Type) where
  meet : C → C → C
  neg : C → C
  zero : C
  atom : X → C

namespace Ops
variable (B : Ops X C)

def join (a b : C) := B.neg (B.meet (B.neg a) (B.neg b))
def below (a b : C) := B.meet a b = a
def incidence (x : X) (a : C) := B.below (B.atom x) a
def minimal (a : C) := a ≠ B.zero ∧ ∀ b, B.below b a → b = B.zero ∨ b = a

/-- An atomic Boolean algebra with a proper ideal indexed by X. -/
structure Laws (B : Ops X C) (j : X → C) : Prop where
  comm : ∀ a b, B.meet a b = B.meet b a
  assoc : ∀ a b c, B.meet (B.meet a b) c = B.meet a (B.meet b c)
  idem : ∀ a, B.meet a a = a
  invol : ∀ a, B.neg (B.neg a) = a
  absorb : ∀ a b, B.meet a (B.join a b) = a
  distr : ∀ a b c, B.meet a (B.join b c) = B.join (B.meet a b) (B.meet a c)
  disjoint : ∀ a, B.meet a (B.neg a) = B.zero
  bottom : ∀ a, B.meet a B.zero = B.zero
  atomic : ∀ a, a ≠ B.zero → ∃ x, B.incidence x a
  atoms : ∀ a, B.minimal a ↔ ∃ x, B.atom x = a
  distinct : Function.Injective B.atom
  small : ∀ x, ∃ y, B.atom x = j y
  lower : ∀ a x, B.below a (j x) → ∃ y, a = j y
  closed : ∀ x y, ∃ z, B.join (j x) (j y) = j z
  proper : ∀ x, j x ≠ B.neg B.zero

end Ops

/-- Fixed finite algebraic theory. Every membership test in the displayed
class and set axioms expands to the equation meet (atom x) a = atom x.
There is no primitive membership relation in this language. -/
def Mereology (B : Ops X C) (j : X → C) (p : X → X → X) : Prop :=
  B.Laws j ∧ NBGInacc B.incidence j p

theorem main :
    ((∃ (X C : Type) (j : X → C) (p : X → X → X) (B : Ops X C), Mereology B j p) ↔
     (∃ (X C : Type) (j : X → C) (p : X → X → X) (r : X → C → Prop), NBGInacc r j p)) ∧
    (∀ (X C : Type) (j : X → C) (p : X → X → X) (r : X → C → Prop),
      NBGInacc r j p → ∃! B : Ops X C, Mereology B j p ∧ B.incidence = r) := by sorry

end OMA.S_mo_228113_c2
