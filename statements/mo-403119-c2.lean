-- corrects: mo-403119
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod

/-!
Stable degree-one classes of orthogonal groups, https://mathoverflow.net/questions/403119
Credit: @pankajarm
The earlier statement concerns quadratic refinements. The question asks about cohomology.
On Z/8 with the product pairing, the action on the generator 2 of the doubles gives a
nonzero character to Z/2. It extends to the full orthogonal group after adjoining any
elementary abelian 2-group orthogonally. Pairing values are exponents of eighth roots
of unity. The argument allows any function on the extra summand, in particular any
nondegenerate symmetric bilinear form there. We express H¹ with trivial coefficients
as homomorphisms. This is a partial result for these stabilizations only.
-/

namespace OMA.S_mo_403119_c2

def Isometry {A : Type} [AddCommGroup A] (p : A → A → Fin 8) (f : A → A) : Prop :=
  Function.Bijective f ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, p (f x) (f y) = p x y

def base (x y : Fin 8) := x * y

def character (f : Fin 8 → Fin 8) : Fin 2 := if f 2 = 2 then 0 else 1

variable {B : Type} [AddCommGroup B]

def form (b : B → B → Fin 8) (x y : Fin 8 × B) := base x.1 y.1 + b x.2 y.2

def extendMap (f : Fin 8 → Fin 8) (x : Fin 8 × B) := (f x.1, x.2)

def signOnDoubles (f : Fin 8 × B → Fin 8 × B) : Fin 2 :=
  if (f (2,0)).1 = 2 then 0 else 1

theorem main :
  (Isometry base (fun x => -x) ∧ character (fun x => -x) = 1) ∧
  (∀ f g, Isometry base f → Isometry base g → character (f ∘ g) = character f + character g) ∧
  ∀ (B : Type) [AddCommGroup B], (∀ x : B, x + x = 0) → ∀ b : B → B → Fin 8,
    (∀ f, Isometry base f → Isometry (form b) (extendMap f) ∧
      signOnDoubles (extendMap (B := B) f) = character f) ∧
    (∀ f g, Isometry (form b) f → Isometry (form b) g →
      signOnDoubles (f ∘ g) = signOnDoubles f + signOnDoubles g) ∧
    (∃ f, Isometry (form b) f ∧ signOnDoubles f = 1) := by sorry

end OMA.S_mo_403119_c2
