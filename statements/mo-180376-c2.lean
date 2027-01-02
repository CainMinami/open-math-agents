-- corrects: mo-180376
import Mathlib

/-!
# MathOverflow 180376 (Alexander Bors)
Benjamin Steinberg identifies this construction as a Rhodes–Tilson two-sided
semidirect product. We characterize exactly its commutative specializations
and give a universal property over the second projection.
-/
namespace OMA.S_mo_180376_c2

variable (A B : Type) [AddCommMonoid A] [CommMonoid B] [DistribMulAction B A]

/-- A right action by additive endomorphisms commuting with the given left action. -/
structure RightAction where
  act : A → B → A
  unit : ∀ x, act x 1 = x
  comp : ∀ x b c, act (act x b) c = act x (b * c)
  zero : ∀ b, act 0 b = 0
  add : ∀ x y b, act (x + y) b = act x b + act y b
  commute : ∀ x (b c : B), act (b • x) c = b • act x c

variable {A B}

def twoSided (r : RightAction A B) (p q : A × B) : A × B :=
  (r.act p.1 q.2 + p.2 • q.1, p.2 * q.2)

def op (p q : A × B) : A × B :=
  (q.2 • p.1 + p.2 • q.1, p.2 * q.2)

/-- The symmetric action is the unique commutative specialization.
For each base homomorphism f, lifts to the product represent f-derivations:
a prescribed first coordinate admits a unique lift iff it is a derivation. -/
theorem main :
    ∀ (A B : Type) [AddCommMonoid A] [CommMonoid B] [DistribMulAction B A],
      (∃ r : RightAction A B, (∀ x b, r.act x b = b • x) ∧ twoSided r = op) ∧
      (∀ r : RightAction A B, (∀ p q, twoSided r p q = twoSided r q p) ↔
        ∀ x b, r.act x b = b • x) ∧
      ∃ P : CommMonoid (A × B), P.one = (0, 1) ∧ P.mul = op ∧
        ∀ (X : Type) [Monoid X] (f : X →* B) (d : X → A),
          (d 1 = 0 ∧ ∀ x y, d (x * y) = f y • d x + f x • d y) ↔
          ∃! h : X →* (A × B), (∀ x, (h x).2 = f x) ∧ ∀ x, (h x).1 = d x := by
  sorry

end OMA.S_mo_180376_c2
