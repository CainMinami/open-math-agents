-- corrects: mo-473957
import Mathlib

/-!
Does the sequence formed by intersecting angle bisectors in a pentagon converge?
https://mathoverflow.net/questions/473957
Credit: @pankajarm

The vertices A, B, C, D, E are numbered 0, ..., 4 cyclically; the new vertex i lies on the bisectors of the angles at the
old vertices i + 2 and i + 3. The parent only exhibits one pentagon that collapses to a point in one step. Here we
restrict the possible limits of the whole iteration. If the five vertex sequences converge, then the limit is never a
genuine pentagon: two cyclically adjacent limit points coincide, and moreover either all five limit points lie on one
line or a third one coincides with these two. In particular no pentagon with distinct adjacent vertices is mapped to
itself.
This is a partial answer to "if they converge, what is the limit?". It does not show that the sequences converge, nor
that all five limit points are equal (the asker's conjecture). No genericity is assumed of the pentagons.
-/

namespace OMA.S_mo_473957_c2

open Filter

abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit vector pointing from `Y` to `X`. -/
noncomputable def dir (Y X : Point) : Point := ‖X - Y‖⁻¹ • (X - Y)

/-- `P` lies on the bisector of the angle `XYZ`: the line through `Y` orthogonal to the difference of the unit vectors
towards `X` and `Z`. (For a zero angle this condition is empty, so it is then weaker than lying on the bisector.) -/
def OnBisector (X Y Z P : Point) : Prop := inner ℝ (P - Y) (dir Y X - dir Y Z) = 0

/-- `P'` is a pentagon obtained from the pentagon `P` by one step of the construction. -/
def Step (P P' : Fin 5 → Point) : Prop :=
  ∀ i, OnBisector (P (i + 1)) (P (i + 2)) (P (i + 3)) (P' i) ∧
    OnBisector (P (i + 2)) (P (i + 3)) (P (i + 4)) (P' i)

theorem main : ∀ (P : ℕ → Fin 5 → Point) (L : Fin 5 → Point),
    (∀ n, Step (P n) (P (n + 1))) →
    (∀ i, Tendsto (fun n => P n i) atTop (nhds (L i))) →
    ∃ i, L i = L (i + 1) ∧ (Collinear ℝ (Set.range L) ∨ L (i + 3) = L i) := by sorry

end OMA.S_mo_473957_c2
