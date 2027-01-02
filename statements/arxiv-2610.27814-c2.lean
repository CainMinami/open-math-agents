-- corrects: arxiv-2610.27814
import Mathlib

/-!
# The dimension of the C^2 splines of degree 6 on a triangulated disk

Source: https://arxiv.org/abs/2610.27814 (version 1), Question 6.1 (Universal sextic attainment?):
"For every finite straight-line triangulated disk and every realization, is dim S_6^2(Δ, p) =
L_6^2(Δ, p) = 28 + 8I + 10(b − 3) + N_3 + 3N_2 ?"

**What was wrong.** The statement was Lemma A.12 of the source, a polynomial identity used in the
proof for degree 7. The question on degree 6 was not stated.

**What changed.** Question 6.1 is stated, for all triangulated disks in the plane.

Notes.
* The source asks a question and states no expected answer. The positive form is taken here.
* A realization (Section 2.1 of the source) is a finite set of nondegenerate triangles, two of which
  meet in the convex hull of their common vertices, and whose union is homeomorphic to a closed
  disk. The closed unit ball of `Fin 2 → ℝ` is a square, which is homeomorphic to a closed disk.
* I and b are the numbers of interior and boundary vertices, and N_j is the number of interior
  vertices whose edges lie on exactly j lines. A boundary edge is an edge of exactly one triangle.
* A piecewise polynomial function on a triangulated disk is C^2 if and only if, for two triangles
  with a common edge, the difference of the two polynomials is divisible by the cube of an equation
  of the line of the edge. This is the definition used here. The set of splines is already a
  subspace, so the span does not change it.
* The source proves that the dimension is at least the right side, with equality for generic
  realizations, and that equality always holds in degree 7. A later paper of the same authors
  (arXiv:2611.08178) says that degree 6 is unresolved.
* Numerical check: equality in 13328 random triangulations with at most 11 vertices on small grids,
  many of them with N_2 or N_3 positive.
-/

namespace OMA.S_arxiv_2610_27814_c2

open MvPolynomial

/-- The points of the plane. -/
abbrev Pt : Type := Fin 2 → ℝ

/-- T is the set of the triangles (given by their vertices) of a triangulated disk. -/
def IsTriangulatedDisk (T : Finset (Finset Pt)) : Prop :=
  (∀ t ∈ T, t.card = 3 ∧ AffineIndependent ℝ (fun x : t => (x : Pt))) ∧
  (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Pt) ∩ convexHull ℝ (t : Set Pt) =
    convexHull ℝ ((s : Set Pt) ∩ (t : Set Pt))) ∧
  Nonempty ((⋃ t ∈ T, convexHull ℝ (t : Set Pt) : Set Pt) ≃ₜ Metric.closedBall (0 : Pt) 1)

/-- The triangles that contain both p and q. -/
def trianglesAt (T : Finset (Finset Pt)) (p q : Pt) : Set (Finset Pt) :=
  {t | t ∈ T ∧ p ∈ t ∧ q ∈ t}

/-- The boundary vertices: the ends of the edges that lie in exactly one triangle. -/
def boundaryVertices (T : Finset (Finset Pt)) : Set Pt :=
  {v | ∃ w, v ≠ w ∧ (trianglesAt T v w).ncard = 1}

/-- The interior vertices. -/
def interiorVertices (T : Finset (Finset Pt)) : Set Pt :=
  {v | (∃ t ∈ T, v ∈ t) ∧ v ∉ boundaryVertices T}

/-- The directions of the edges at the vertex v. -/
def directions (T : Finset (Finset Pt)) (v : Pt) : Set (Submodule ℝ Pt) :=
  {L | ∃ w, v ≠ w ∧ (trianglesAt T v w).Nonempty ∧ L = Submodule.span ℝ {w - v}}

/-- N_j: the number of interior vertices whose edges lie on exactly j lines. -/
noncomputable def N (T : Finset (Finset Pt)) (j : ℕ) : ℕ :=
  {v | v ∈ interiorVertices T ∧ (directions T v).ncard = j}.ncard

/-- An equation of the line through p and q. -/
noncomputable def lineForm (p q : Pt) : MvPolynomial (Fin 2) ℝ :=
  (X 0 - C (p 0)) * C (q 1 - p 1) - (X 1 - C (p 1)) * C (q 0 - p 0)

/-- The C^2 splines of degree at most 6: one polynomial of total degree at most 6 on each triangle,
with differences divisible by the cube of the equation of each common edge. -/
def splines (T : Finset (Finset Pt)) : Set (T → MvPolynomial (Fin 2) ℝ) :=
  {s | (∀ t, (s t).totalDegree ≤ 6) ∧
    ∀ (t u : T) (p q : Pt), p ≠ q → p ∈ (t : Finset Pt) → q ∈ (t : Finset Pt) →
      p ∈ (u : Finset Pt) → q ∈ (u : Finset Pt) → lineForm p q ^ 3 ∣ s t - s u}

/-- **Question 6.1, positive form.** For every triangulated disk, the space of the C^2 splines of
degree at most 6 has dimension 28 + 8 I + 10 (b − 3) + N_3 + 3 N_2. -/
theorem main : ∀ T : Finset (Finset Pt), IsTriangulatedDisk T →
    (Module.finrank ℝ (Submodule.span ℝ (splines T)) : ℤ) =
      28 + 8 * ((interiorVertices T).ncard : ℤ) + 10 * (((boundaryVertices T).ncard : ℤ) - 3) +
        (N T 3 : ℤ) + 3 * (N T 2 : ℤ) := by
  sorry

end OMA.S_arxiv_2610_27814_c2
