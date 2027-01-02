-- corrects: mo-227849
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Basic

/-!
Is the universality of the surreal number line a weak global choice principle?, https://mathoverflow.net/questions/227849
Credit: @pankajarm
The earlier statement gives the countable rational analogy. The question asks about
choice and surreal universality. Given an embedding into surreal sign strings, one
rule uniquely selects a point of each nonempty Dedekind-complete suborder. It takes the
relative supremum of the lowest slice at the first varying digit, or the sole point.
Lengths lie in one well-order, with digits 0, 1, 2 for minus, end and plus.
This partial result concerns types and leaves the implications in GB for global choice open.
-/

namespace OMA.S_mo_227849_c2

structure SignString (I : Type) [LinearOrder I] where
  len : I
  digit : I → ℕ
  signs : ∀ i, i < len → digit i = 0 ∨ digit i = 2
  stops : ∀ i, len ≤ i → digit i = 1

variable {X I : Type} [LinearOrder X] [LinearOrder I]

def Earlier (u v : SignString I) : Prop :=
  ∃ k : I, (∀ j, j < k → u.digit j = v.digit j) ∧ u.digit k < v.digit k

def RelLub (S T : Set X) (z : X) : Prop :=
  z ∈ S ∧ (∀ x ∈ T, x ≤ z) ∧ (∀ y ∈ S, (∀ x ∈ T, x ≤ y) → z ≤ y)

def CompletePart (S : Set X) : Prop :=
  ∀ T : Set X, T ⊆ S → T.Nonempty → (∃ y ∈ S, ∀ x ∈ T, x ≤ y) → ∃ z, RelLub S T z

def Splits (f : X → SignString I) (S : Set X) (i : I) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, (f x).digit i < (f y).digit i

def Low (f : X → SignString I) (S : Set X) (i : I) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, (f x).digit i ≤ (f y).digit i}

def Selected (f : X → SignString I) (S : Set X) (z : X) : Prop :=
  (S.Subsingleton ∧ z ∈ S) ∨
  ∃ i, Splits f S i ∧ (∀ j, Splits f S j → ¬ j < i) ∧ RelLub S (Low f S i) z

theorem main :
    ∀ (I X : Type) [LinearOrder I] [LinearOrder X],
    WellFounded ((· < ·) : I → I → Prop) →
    ∀ f : X → SignString I, (∀ x y, x < y ↔ Earlier (f x) (f y)) →
    ∀ S : Set X, S.Nonempty → CompletePart S → ∃! z, z ∈ S ∧ Selected f S z := by sorry

end OMA.S_mo_227849_c2
