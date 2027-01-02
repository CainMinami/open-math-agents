-- corrects: mo-381972
import Mathlib

namespace OMA.S_mo_381972_c2

/-! Differential rig categories, https://mathoverflow.net/questions/381972
In Set, which invertible doubling coalgebras occur at the unit, and when
is its endomorphism monoid trivial? The last conjunct refutes the Edit
even with the asserted countable-power equivalence. -/

structure Derivation where
  D : Type → Type
  map : {X Y : Type} → (X → Y) → D X → D Y
  ident : ∀ (X : Type) (x : D X), map id x = x
  comp : ∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) (x : D X),
    map (g ∘ f) x = map g (map f x)
  add : ∀ X Y, D (X ⊕ Y) ≃ (D X ⊕ D Y)
  naturalAdd : ∀ {X Y U V : Type} (f : X → U) (g : Y → V) (x : D (X ⊕ Y)),
    add U V (map (Sum.map f g) x) = Sum.map (map f) (map g) (add X Y x)
  mul : ∀ X Y, D (X × Y) ≃ ((D X × Y) ⊕ (X × D Y))
  naturalMul : ∀ {X Y U V : Type} (f : X → U) (g : Y → V) (x : D (X × Y)),
    mul U V (map (Prod.map f g) x) =
      Sum.map (Prod.map (map f) g) (Prod.map f (map g)) (mul X Y x)

def split (d : Derivation) (x : d.D Unit) : d.D Unit ⊕ d.D Unit :=
  Sum.map Prod.fst Prod.snd (d.mul Unit Unit (d.map (fun u : Unit => (u,u)) x))

abbrev EndUnit (d : Derivation) := d.D Unit → d.D Unit

theorem main :
    (∀ (A : Type) (s : A ≃ A ⊕ A), ∃ (d : Derivation) (e : d.D Unit ≃ A),
      ∀ x, Sum.map e e (split d x) = s (e x)) ∧
    (∀ d : Derivation, Function.Bijective (split d) ∧
      (Subsingleton (EndUnit d) ↔ IsEmpty (d.D Unit)) ∧
      ∀ Z : Type, Nonempty ((d.D Unit → Z) ≃ (ℕ → d.D Unit → Z))) ∧
    (∃ d : Derivation, ¬ Subsingleton (EndUnit d) ∧
      Nonempty (EndUnit d ≃ (ℕ → EndUnit d))) := by sorry

end OMA.S_mo_381972_c2
