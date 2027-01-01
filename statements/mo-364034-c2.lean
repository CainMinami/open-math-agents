-- corrects: mo-364034
import Mathlib

/-!
A precise interpretation of the coordinate-substitution suggestion in the comments
on https://mathoverflow.net/questions/364034. A plane computation is reduced to
real arithmetic on distances, with arbitrary affine constructions, including
extrapolation. Point variables can range over construction expressions because
their interpretation is onto. Thus even constraints involving unknown points can
be translated, without claiming a decision procedure for arbitrary real arithmetic.

The only metric input is the squared side table of a reference triangle.
For a fixed observer, Stewart's directed-length identity solved for the squared
distance to the point at parameter t gives the operation below. Its polynomial
form also works for coincident endpoints. Each expression compiles to a function
of the observer's three squared distances. To compute the cross term between
children we use one child as observer of the other.
-/

namespace OMA.S_mo_364034_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

inductive Expr where
  | vertex (i : Fin 3)
  | join (a b : Expr) (t : ℝ)

noncomputable def point (F : Fin 3 → Plane) : Expr → Plane
  | .vertex i => F i
  | .join a b t => (1 - t) • point F a + t • point F b

noncomputable def stewart (t u v w : ℝ) : ℝ :=
  (1 - t) * u + t * v - t * (1 - t) * w

noncomputable def compile (D : Fin 3 → Fin 3 → ℝ) : Expr → (Fin 3 → ℝ) → ℝ
  | .vertex i => fun r => r i
  | .join a b t => fun r =>
    stewart t (compile D a r) (compile D b r)
      (compile D b (fun i => compile D a (D i)))

noncomputable def computeSq (D : Fin 3 → Fin 3 → ℝ) (a b : Expr) : ℝ :=
  compile D b (fun i => compile D a (D i))

noncomputable def sides (F : Fin 3 → Plane) (i j : Fin 3) : ℝ :=
  dist (F i) (F j) ^ 2

theorem main :
    (∃ F : Fin 3 → Plane, Function.Surjective (point F)) ∧
    (∀ (F : Fin 3 → Plane) (a b : Expr),
      computeSq (sides F) a b = dist (point F a) (point F b) ^ 2) := by sorry

end OMA.S_mo_364034_c2
