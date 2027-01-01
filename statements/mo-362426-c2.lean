-- corrects: mo-362426
import Mathlib

namespace OMA.S_mo_362426_c2

/-!
A semantic existence answer to MathOverflow 362426, in the class of thin
*-autonomous categories. Arrows are inequalities. Parallel arrows are equal,
so all coherence, naturality and Beck diagrams commute once their arrows exist.
The closed structure is x ⊸ y = n (t x (n y)). The two mixed strength maps
express compatibility across the two monoidal structures. The model consists
of arbitrary powers of the four-element nilpotent minimum chain.
-/

structure Linear {A : Type} [PartialOrder A] (t p : A → A → A)
    (n f g : A → A) (e d : A) : Prop where
  symm : ∀ x y, t x y = t y x
  assoc : ∀ x y z, t (t x y) z = t x (t y z)
  unit : ∀ x, t e x = x
  tensorMono : ∀ x y z, x ≤ y → t x z ≤ t y z
  dual : ∀ x, n (n x) = x
  contra : ∀ x y, x ≤ y → n y ≤ n x
  closed : ∀ x y z, t x y ≤ z ↔ y ≤ n (t x (n z))
  bottom : n e = d
  parDef : ∀ x y, p x y = n (t (n x) (n y))
  parUnit : ∀ x, p d x = x
  bangMono : ∀ x y, x ≤ y → f x ≤ f y
  whyMono : ∀ x y, x ≤ y → g x ≤ g y
  deMorgan : ∀ x, g x = n (f (n x))
  counit : ∀ x, f x ≤ x
  comul : ∀ x, f x ≤ f (f x)
  eta : ∀ x, x ≤ g x
  mul : ∀ x, g (g x) ≤ g x
  bangUnit : e ≤ f e
  bangTensor : ∀ x y, t (f x) (f y) ≤ f (t x y)
  whyUnit : g d ≤ d
  whyPar : ∀ x y, g (p x y) ≤ p (g x) (g y)
  weaken : ∀ x, f x ≤ e
  contract : ∀ x, f x ≤ t (f x) (f x)
  coweaken : ∀ x, d ≤ g x
  cocontract : ∀ x, p (g x) (g x) ≤ g x
  strength : ∀ x y, t (f x) (g y) ≤ g (t x y)
  costrength : ∀ x y, f (p x y) ≤ p (f x) (g y)

def Beck {A : Type} [PartialOrder A] (f g : A → A) : Prop :=
  ∀ x, f (g x) ≤ g (f x)

def Mixed {A : Type} [PartialOrder A] (f g : A → A) : Prop :=
  (∀ x, f x ≤ g x) ∧ (∀ x y z, f x ≤ g y → f y ≤ g z → f x ≤ g z)

abbrev V := Fin 4
def negV (x : V) : V := 3 - x
def tenV (x y : V) : V := if negV x < y then min x y else 0
def parV (x y : V) : V := negV (tenV (negV x) (negV y))
def bangV (x : V) : V := if 2 ≤ x then x else 0
def whyV (x : V) : V := negV (bangV (negV x))

def power (I : Type) (u : V → V) (x : I → V) := fun i => u (x i)
def binary (I : Type) (u : V → V → V) (x y : I → V) := fun i => u (x i) (y i)

theorem main :
    (∀ (A : Type) [PartialOrder A] (t p : A → A → A) (n f g : A → A) (e d : A),
      Linear t p n f g e d → (Beck f g ↔ Mixed f g)) ∧
    (∀ (I : Type) [Nonempty I],
      let t := binary I tenV
      let p := binary I parV
      let f := power I bangV
      let g := power I whyV
      Linear t p (power I negV) f g (fun _ => 3) (fun _ => 0) ∧
      Beck f g ∧ Mixed f g ∧
      (∃ x, f x ≠ x ∧ g (f x) ≠ x) ∧ (∃ x, g x ≠ x ∧ f (g x) ≠ x) ∧
      (∃ x, t x x ≠ x) ∧ (∃ x y, ¬ f x ≤ g y)) := by sorry

end OMA.S_mo_362426_c2
