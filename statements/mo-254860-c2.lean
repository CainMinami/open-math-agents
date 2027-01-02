-- corrects: mo-254860
import Mathlib.Init

/-!
Quadratic twists and semilinear actions, https://mathoverflow.net/questions/254860
Credit: @pankajarm
Background for Michael's question following znt's comment. In the rational
quadratic algebra Q[t]/(t²−D) with D nonzero, multiplication by t is an
invertible module map from negative conjugation to conjugation. We give
its inverse and classify all intertwining multipliers as multiples of t.
This models the descent mechanism without constructing p-adic period fields.
-/

namespace OMA.S_mo_254860_c2

abbrev Quad := Rat × Rat

def mulQ (D : Rat) (x y : Quad) : Quad :=
  (x.1*y.1 + D*x.2*y.2, x.1*y.2 + x.2*y.1)

def conjugateQ (x : Quad) : Quad := (x.1, -x.2)

def twisted (x : Quad) : Quad := (-x.1, x.2)

def unwind (D : Rat) (x : Quad) : Quad := (x.2, x.1 / D)

theorem main : ∀ D : Rat, D ≠ 0 →
    let f := mulQ D (0, 1)
    (∀ x, unwind D (f x) = x ∧ f (unwind D x) = x) ∧
    (∀ a x, f (mulQ D a x) = mulQ D a (f x)) ∧
    (∀ x, conjugateQ (f x) = f (twisted x)) ∧
    (∀ a : Quad, (∀ x, conjugateQ (mulQ D a x) = mulQ D a (twisted x)) ↔ a.1 = 0)
    := by sorry

end OMA.S_mo_254860_c2
