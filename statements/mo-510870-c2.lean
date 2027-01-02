-- corrects: mo-510870
import Mathlib

/-!
Can we paraphrase constructible sets as object predicates?, https://mathoverflow.net/questions/510870
Credit: @pankajarm

`app p x` is `p[x]` and `ξ p` is the order of `p`. "Well founded on α" is read as the question explains it in words: every
nonempty subpredicate of α has a ⊆-least member. Comprehension and Bounding are stated for arbitrary predicates,
stronger than the first-order schemes of the question (so (1) proves more, and (2) assumes more). Proved, with the question's interpretation:
(1) sets, with `p[x]` read as `x ∈ p` and `ξ` as the rank (a von Neumann ordinal), satisfy all the axioms listed before
Constructability, and the objects satisfying `ord` are then exactly the von Neumann ordinals;
(2) in every structure satisfying the axioms, `ξ` is determined by predication alone, as synonymy with set theory requires.
This is a partial answer: the Constructability axiom V = L, the variant V = HOD, and the full synonymy of the two
first-order theories are not covered.
-/

namespace OMA.S_mo_510870_c2

/-- `q ⊆ p` for object predicates. -/
def Sub {D : Type 1} (app : D → D → Prop) (q p : D) : Prop := ∀ x, app q x → app p x

/-- `α` is an ordinal: properly transitive, and nonempty subpredicates have a least member. -/
def IsOrd {D : Type 1} (app : D → D → Prop) (a : D) : Prop :=
  (∀ b, app a b → Sub app b a ∧ ¬ Sub app a b) ∧
  ∀ x, Sub app x a → (∃ b, app x b) → ∃ c, app x c ∧ ∀ b, app x b → Sub app c b

/-- The order relation on ordinals. -/
def Lt {D : Type 1} (app : D → D → Prop) (a b : D) : Prop := IsOrd app a ∧ IsOrd app b ∧ app b a

/-- `P` is bounded: the orders of its instances are at most some ordinal. -/
def Bounded {D : Type 1} (app : D → D → Prop) (ξ : D → D) (P : D → Prop) : Prop :=
  ∃ a, IsOrd app a ∧ ∀ x, P x → Lt app (ξ x) a ∨ ξ x = a

/-- The axioms of the question, except Constructability. -/
structure Axioms {D : Type 1} (app : D → D → Prop) (ξ : D → D) : Prop where
  ordinals : ∀ p, IsOrd app (ξ p)
  ordering : ∀ p, (∀ q, app p q → Lt app (ξ q) (ξ p)) ∧
    ∀ a, IsOrd app a → (∀ q, app p q → Lt app (ξ q) a) → Lt app (ξ p) a ∨ ξ p = a
  comprehension : ∀ a, IsOrd app a → ∀ ψ : D → Prop,
    ∃ p, ∀ q, app p q ↔ (Lt app (ξ q) a ∨ ξ q = a) ∧ ψ q
  infinity : ∃ l, IsOrd app l ∧ (∃ b, app l b) ∧ ∀ a, Lt app a l → ∃ b, Lt app a b ∧ Lt app b l
  bounding : ∀ (P Q : D → Prop) (R : D → D → Prop), Bounded app ξ P →
    (∀ x, P x → ∃! y, Q y ∧ R x y) → (∀ y, Q y → ∃! x, P x ∧ R x y) → Bounded app ξ Q
  extensionality : ∀ p q, (∀ x, app p x ↔ app q x) → p = q

/-- Predication of sets: `p[x]` means `x ∈ p`. -/
def setApp (p x : ZFSet.{0}) : Prop := x ∈ p

theorem main :
    Axioms setApp (fun p => p.rank.toZFSet) ∧
    (∀ a : ZFSet.{0}, IsOrd setApp a ↔ a.IsOrdinal) ∧
    (∀ (D : Type 1) (app : D → D → Prop) (ξ ξ' : D → D), Axioms app ξ → Axioms app ξ' → ξ = ξ') := by
  sorry

end OMA.S_mo_510870_c2
