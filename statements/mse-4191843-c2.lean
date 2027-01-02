-- corrects: mse-4191843
import Mathlib

/-!
Another 6 points circle associated with a triangle?
https://math.stackexchange.com/questions/4191843/another-6-points-circle-associated-with-a-triangle
Credit: @Harry-Jing

What the source asks (user A Z). For a triangle ABC and a point D, draw the inscribed and the circumscribed circles
of the three triangles ABD, BCD, ACD. Running along the arcs ADB, BDA, BDC, CDB, ADC, CDA of the circumscribed
circles, mark the first point where each arc meets the inscribed circle of the neighbouring triangle (the six orange
points K, L, M, N, O, P of the figure). Conjecture: for any triangle ABC there is a special location of D for which
these six points are concyclic. Is this true or not?

What this edition states. A PARTIAL answer: the conjecture is true for EVERY isosceles triangle (any apex angle, the
equilateral triangle included). If AB = AC, there is a point D strictly inside the triangle for which the six orange
points exist, are pairwise distinct and lie on one circle; moreover D and the center of that circle lie on the axis
of symmetry, the bisector of the angle BAC. This is the case which the answer by user sirous in the thread
(https://math.stackexchange.com/a/4193239) singles out: it asserts, from a figure and without proof, that in an
isosceles triangle the center of the circle is on the bisector of the angle BAC.

What is NOT covered. Triangles with three different sides: nothing is claimed about them here, and the general
conjecture is not decided by this statement (numerical experiments suggest that it fails for such triangles, with a
very small defect). Uniqueness of D and a construction of D are not claimed either.

What the earlier statement got wrong. It only exhibited, for one equilateral triangle with D at its center, one
crossing point and its images under the six symmetries of the figure, which are trivially at the same distance from
the center; it had no variable triangle, no special location of D, and did not say which crossing points are meant.

Conventions. The plane is the Euclidean plane with its usual distance. Strictly inside means with three positive
barycentric coordinates. An inscribed circle is a circle with center strictly inside the triangle and tangent to its
three side lines; a circumscribed circle is a circle through the three vertices. The first crossing point on the arc
which starts at the vertex Y and runs through D is described as the one of the two crossing points that is closer to
Y: for the point D of the theorem the arc from Y to D is shorter than a half circle and contains both crossing
points, so the one met first is the closer one.
-/

namespace OMA.S_mse_4191843_c2

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `D` lies strictly inside the triangle `X Y Z`: it has three positive barycentric coordinates. -/
def StrictlyInside (D X Y Z : Plane) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧ D = x • X + y • Y + z • Z

/-- `s` is the circumscribed circle of the triangle `X Y Z`. -/
def IsCircumcircle (s : Sphere Plane) (X Y Z : Plane) : Prop :=
  X ∈ s ∧ Y ∈ s ∧ Z ∈ s

/-- `t` is the inscribed circle of the triangle `X Y Z`: its center is strictly inside the triangle and it is tangent
to the three side lines. -/
def IsIncircle (t : Sphere Plane) (X Y Z : Plane) : Prop :=
  0 < t.radius ∧ StrictlyInside t.center X Y Z ∧
    t.IsTangent line[ℝ, X, Y] ∧ t.IsTangent line[ℝ, Y, Z] ∧ t.IsTangent line[ℝ, Z, X]

/-- `P` is the orange point near the vertex `Y` on the arc `Y D X`: the circumscribed circle of `X Y D` and the
inscribed circle of the neighbouring triangle `Y Z D` meet in two different points `P` and `Q`, and `P` is the one
closer to `Y`, that is, the one met first on the way from `Y` to `D`. -/
def IsFirstCrossing (X Y Z D P : Plane) : Prop :=
  ∃ s t : Sphere Plane, IsCircumcircle s X Y D ∧ IsIncircle t Y Z D ∧
    P ∈ s ∧ P ∈ t ∧ ∃ Q : Plane, Q ∈ s ∧ Q ∈ t ∧ dist P Y < dist Q Y

/-- The circle `c` passes through the six orange points `K, L, M, N, O, P` (names as in the figure of the source) of
the triangle `A B C` and the point `D`, and these are six different points. -/
def IsSixPointCircle (A B C D : Plane) (c : Sphere Plane) : Prop :=
  ∃ K L M N O P : Plane,
    IsFirstCrossing C B A D K ∧ IsFirstCrossing A B C D L ∧
    IsFirstCrossing A C B D M ∧ IsFirstCrossing B C A D N ∧
    IsFirstCrossing B A C D O ∧ IsFirstCrossing C A B D P ∧
    [K, L, M, N, O, P].Nodup ∧
    K ∈ c ∧ L ∈ c ∧ M ∈ c ∧ N ∈ c ∧ O ∈ c ∧ P ∈ c

/-- For every isosceles triangle there is a point `D` strictly inside it, on the axis of symmetry, such that the six
orange points are concyclic, on a circle whose center is also on the axis of symmetry. -/
theorem main : ∀ A B C : Plane, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C →
    ∃ (D : Plane) (c : Sphere Plane), StrictlyInside D A B C ∧ 0 < c.radius ∧
      IsSixPointCircle A B C D c ∧
      dist D B = dist D C ∧ dist c.center B = dist c.center C := by sorry

end OMA.S_mse_4191843_c2
