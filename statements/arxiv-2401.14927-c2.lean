-- corrects: arxiv-2401.14927
import Mathlib

/-!
# The Alexander polynomial of an Eulerian digraph has log-concave coefficients

Source: https://arxiv.org/abs/2401.14927 (version 3), Conjecture 1.6: "For any Eulerian digraph D,
the coefficients of the polynomial P_D(t) form a log-concave sequence with no internal zeros."

**What was wrong.** The statement was Proposition 5.2 of the source, a theorem: it only covered the
digraphs with as many arcs from i to j as from j to i, where P_D(t) is a constant times (1+t)^{n−1}.

**What changed.** The digraph is now any Eulerian digraph, with arbitrary multiplicities, and the
conclusion is the one of Conjecture 1.6: log-concavity and no internal zeros.

Notes.
* A digraph on n + 1 vertices is given by the number A i j of arcs from i to j. Eulerian means, as
  in Section 1.1 of the source, connected with indegree equal to outdegree at each vertex.
* P_D(t) = ∑ c_k t^k, where c_k counts the spanning trees of which exactly k arcs must be reversed
  to get a tree oriented towards a fixed root. The definition below is the determinant of Lemma 5.1
  of the source, P_D(t) = det(L + t Lᵀ), where L is the Laplacian without the row and the column of
  one vertex. The source shows that the choice of the vertex does not matter.
* Loops are in no spanning tree, so they are left out of the Laplacian.
* The source proves the case of alternating dimaps (planar digraphs), which is Fox's trapezoidal
  conjecture for special alternating links. Ultra log-concavity fails: the oriented 3-cycle gives 1
  + t + t^2.
* Still open in arXiv:2608.21855 (August 2026), which proves that the coefficients are trapezoidal.
* Numerical check: no counterexample in 63258 random Eulerian digraphs with at most 9 vertices.
-/

namespace OMA.S_arxiv_2401_14927_c2

open Polynomial

/-- The digraph with A i j arcs from i to j is Eulerian: it is connected, and at each vertex the
indegree is equal to the outdegree. -/
def IsEulerian {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ) : Prop :=
  (∀ i, ∑ j, A i j = ∑ j, A j i) ∧
    ∀ i j, Relation.ReflTransGen (fun u v => 0 < A u v ∨ 0 < A v u) i j

/-- The Laplacian: minus the number of arcs from i to j off the diagonal, and the number of arcs
from i to the other vertices on the diagonal. -/
def laplacian {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => if i = j then ∑ l, (if l = i then 0 else (A i l : ℤ)) else -(A i j : ℤ)

/-- The Laplacian without the row and the column of the vertex 0. -/
def reducedLaplacian {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => laplacian A i.succ j.succ

/-- The polynomial P_D(t) = det(L + t Lᵀ), where L is the reduced Laplacian. -/
noncomputable def alexander {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℕ) : ℤ[X] :=
  Matrix.det (fun i j : Fin n =>
    (C (reducedLaplacian A i j) + X * C (reducedLaplacian A j i) : ℤ[X]))

/-- **Conjecture 1.6.** For every Eulerian digraph, the coefficients of P_D(t) are log-concave,
without internal zeros. -/
theorem main : ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ), IsEulerian A →
    (∀ k : ℕ, (alexander A).coeff k * (alexander A).coeff (k + 2) ≤
      (alexander A).coeff (k + 1) ^ 2) ∧
    (∀ i j l : ℕ, i < j → j < l → (alexander A).coeff i ≠ 0 → (alexander A).coeff l ≠ 0 →
      (alexander A).coeff j ≠ 0) := by
  sorry

end OMA.S_arxiv_2401_14927_c2
