-- corrects: mo-514710
import Mathlib

/-!
Two sufficient criteria for the question at https://mathoverflow.net/questions/514710.

* In any topos, an extensionality law for a family of Ω-valued observations
  remains valid if one retains only their top fibres. Take the input object
  to be a context times Ω and the observations to be the operations being
  compared. In particular two nuclei with the same internal dense opens agree,
  even without the nucleus axioms. The fibres are subobjects, not sets of points.
* Universal Horn laws in the Heyting language descend from Ω of Sh(L).
  We give an exact frame inequality test for internal validity too. Booleanity
  is the empty-premise law ⊤ ≤ x ⊔ (x ⇨ ⊥).
-/
namespace OMA.S_mo_514710_c2

open CategoryTheory CategoryTheory.Limits

noncomputable def topFibre {C : Type 1} [Category.{0} C] [HasPullbacks C]
    (c : Subobject.Classifier C) {X : C} (f : X ⟶ c.Ω) : Subobject X :=
  (Subobject.pullback f).obj (Subobject.mk c.truth)

/-- Frame terms, with variables indexed by V. -/
inductive Term (V : Type) where
  | var (i : V)
  | one
  | zero
  | meet (a b : Term V)
  | join (a b : Term V)
  | imp (a b : Term V)

/-- Ω(U) is the downset of U. Restriction is intersection, and implication
in the downset is ambient implication intersected with its relative top. -/
def Term.atOpen {V L : Type} [Order.Frame L] (u : L) (x : V → L) : Term V → L
  | .var i => u ⊓ x i
  | .one => u
  | .zero => ⊥
  | .meet a b => a.atOpen u x ⊓ b.atOpen u x
  | .join a b => a.atOpen u x ⊔ b.atOpen u x
  | .imp a b => u ⊓ (a.atOpen u x ⇨ b.atOpen u x)

structure Law (V I : Type) where
  lhs : I → Term V
  rhs : I → Term V
  left : Term V
  right : Term V

/-- Kripke–Joyal semantics for universal Horn sentences. Quantification
visits every open and every tuple of sections there. The further restriction
for logical implication is absorbed into u, since all tuples are quantified. -/
def Law.internal {V I : Type} (p : Law V I) (L : Type) [Order.Frame L] : Prop :=
  ∀ (u : L) (x : V → L), (∀ i, (p.lhs i).atOpen u x ≤ (p.rhs i).atOpen u x) →
    p.left.atOpen u x ≤ p.right.atOpen u x

def Law.external {V I : Type} (p : Law V I) (L : Type) [Order.Frame L] : Prop :=
  ∀ x : V → L, (∀ i, (p.lhs i).atOpen ⊤ x ≤ (p.rhs i).atOpen ⊤ x) →
    p.left.atOpen ⊤ x ≤ p.right.atOpen ⊤ x

/-- Compare the truth values of the hypotheses and the conclusion in L. -/
def Law.test {V I : Type} (p : Law V I) (L : Type) [Order.Frame L] : Prop :=
  ∀ x : V → L, (⨅ i, ((p.lhs i).atOpen ⊤ x ⇨ (p.rhs i).atOpen ⊤ x)) ≤
    (p.left.atOpen ⊤ x ⇨ p.right.atOpen ⊤ x)

def booleanLaw : Law Unit Empty where
  lhs := Empty.elim
  rhs := Empty.elim
  left := .one
  right := .join (.var ()) (.imp (.var ()) .zero)

theorem main :
    (∀ (C : Type 1) [Category.{0} C] [HasPullbacks C] (c : Subobject.Classifier C)
      (X : C) (S I : Type) (f : S → I → (X ⟶ c.Ω)),
      Function.Injective f ↔ Function.Injective (fun s i => topFibre c (f s i))) ∧
    (∀ (V I L : Type) [Order.Frame L] (p : Law V I),
      (p.internal L ↔ p.test L) ∧ (p.internal L → p.external L)) ∧
    (∀ (L : Type) [Order.Frame L],
      booleanLaw.internal L ↔ ∀ x : L, x ⊔ xᶜ = ⊤) := by sorry

end OMA.S_mo_514710_c2
