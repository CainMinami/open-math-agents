-- corrects: mo-26663
import Mathlib

/-! # Expected degree in a tetrahedralization
https://mathoverflow.net/questions/26663

At a vertex the three outgoing edges of each incident tetrahedron form a basis.
Strictly positive coordinates describe the interior of its tangent cone.
The local non-overlap condition records that a ray cannot enter the interiors
of two different cells at the same vertex. Indeed a sufficiently short initial
segment of such a ray would be inside both tetrahedra.
-/

namespace OMA.S_mo_26663_c2

abbrev Point := Fin 3 → ℝ
abbrev Cells := Finset (Finset Point)
abbrev Frame := Module.Basis (Fin 3) ℝ Point

def EdgeFrame (v : Point) (c : Finset Point) (b : Frame) : Prop :=
  ∀ i, v + b i ∈ c

def Enters (v : Point) (c : Finset Point) (w : Point) : Prop :=
  ∃ b : Frame, EdgeFrame v c b ∧ ∀ i, 0 < b.coord i w

/-- A face-to-face subdivision of the convex hull using every site.
The last two clauses express nondegeneracy and non-overlap locally. -/
def IsMesh (S : Finset Point) (t : Cells) : Prop :=
  (∀ v ∈ S, ∃ c ∈ t, v ∈ c) ∧
  (⋃ c ∈ t, convexHull ℝ (c : Set Point)) = convexHull ℝ (S : Set Point) ∧
  (∀ c ∈ t, ∀ d ∈ t, convexHull ℝ (c : Set Point) ∩ convexHull ℝ (d : Set Point) =
    convexHull ℝ ((c : Set Point) ∩ (d : Set Point))) ∧
  (∀ c ∈ t, ∀ v ∈ c, ∃ b : Frame, EdgeFrame v c b) ∧
  ∀ c ∈ t, ∀ d ∈ t, ∀ v ∈ c, v ∈ d → ∀ w, Enters v c w → Enters v d w → c = d

noncomputable def triangulations (S : Finset Point) : Finset Cells := by
  classical
  exact (S.powersetCard 4).powerset.filter (IsMesh S)

noncomputable def degree (v : Point) (t : Cells) : ℕ := by
  classical
  exact (t.filter (fun c => v ∈ c)).card

/-- The expectation for independent uniform choices of mesh and site. -/
theorem main : ∀ (S : Finset Point), 4 ≤ S.card →
    (∀ c ∈ S.powersetCard 4, AffineIndependent ℝ ((↑) : c → Point)) →
    (triangulations S).Nonempty →
    ((∑ t ∈ triangulations S, ∑ v ∈ S, degree v t : ℕ) : ℝ) /
      ((triangulations S).card * (S.card : ℝ)) ≤
      2 * ((S.card : ℝ) - 1) := by sorry

end OMA.S_mo_26663_c2
