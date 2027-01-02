-- corrects: mo-209824
import Mathlib

/-!
Lattice parallelogram of minimal area containing convex lattice polygon,
https://mathoverflow.net/questions/209824
Credit: @Harry-Jing

The source (Fedor Petrov) asks for the minimal constant `α` such that every convex lattice polygon
`F` lies in a lattice parallelogram `P ⊇ F` with `A(P) ≤ α A(F)`, and says: it is not hard to show
that `α ≤ 4`, by an argument with an affine diameter `AB` of `F` and the two vertices `C`, `D` of
`F` farthest from the line `AB`. The thread does not determine the minimal constant; the answer
posted there only treats shapes that are not thin, which the asker points out is not enough.

This edition is a PARTIAL ANSWER: it states the upper bound that the source itself settles, namely
that the constant `4` has the required property: every convex lattice polygon `F` is contained in a
lattice parallelogram `P` with `A(P) ≤ 4 A(F)`. The result is the one sketched in the question by
Fedor Petrov (a known competition problem); the argument is carried out for every convex lattice
polygon with nonempty interior.

What the earlier statement got wrong: it proved only the trivial lower bound `2 ≤ α` from the unit
lattice triangle, and none of the source's argument. What is NOT covered: the exact value of the
minimal constant (open in the thread; it lies between `2` and `4`), and the lower bound `2` itself,
which is not restated here.

Conventions:
* The plane is `Fin 2 → ℝ` with Lebesgue measure `MeasureTheory.volume`; the area of a set is
  `(volume s).toReal` (all sets involved are bounded, so their measure is finite).
* `latticePt z` is the point of the plane with integer coordinates `z = (z.1, z.2) ∈ ℤ × ℤ`.
* A convex lattice polygon is the convex hull of a finite set of lattice points which has nonempty
  interior (a nondegenerate polygon).
* A lattice parallelogram is `{v + s a + t b | s, t ∈ [0, 1]}` with `v, a, b` lattice points, so its
  four vertices `v, v + a, v + b, v + a + b` are lattice points. The definition admits degenerate
  ones (`a`, `b` parallel), but such a set has area zero and cannot contain a polygon with nonempty
  interior, so the parallelogram given by the theorem is automatically nondegenerate.
-/

namespace OMA.S_mo_209824_c2

/-- The point of the plane with integer coordinates `z`. -/
def latticePt (z : ℤ × ℤ) : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]

/-- `F` is a convex lattice polygon: the convex hull of finitely many lattice points, with
nonempty interior. -/
def IsConvexLatticePolygon (F : Set (Fin 2 → ℝ)) : Prop :=
  ∃ S : Finset (ℤ × ℤ), F = convexHull ℝ (latticePt '' (S : Set (ℤ × ℤ))) ∧
    (interior F).Nonempty

/-- The lattice parallelogram with vertex `v` and sides `a`, `b`. -/
def latticeParallelogram (v a b : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = latticePt v + s • latticePt a + t • latticePt b}

/-- Area: Lebesgue measure of a subset of the plane, as a real number. -/
noncomputable def area (s : Set (Fin 2 → ℝ)) : ℝ := (MeasureTheory.volume s).toReal

/-- Petrov's bound: the constant `4` works, i.e. every convex lattice polygon lies in a lattice
parallelogram of at most four times its area. -/
theorem main : ∀ F : Set (Fin 2 → ℝ), IsConvexLatticePolygon F →
    ∃ v a b : ℤ × ℤ, F ⊆ latticeParallelogram v a b ∧
      area (latticeParallelogram v a b) ≤ 4 * area F := by
  sorry

end OMA.S_mo_209824_c2
