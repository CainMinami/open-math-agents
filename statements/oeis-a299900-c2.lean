-- corrects: oeis-a299900
import Mathlib

/-!
A299900: Coordination sequence for the ftu 3D tiling with respect to the second type of node, https://oeis.org/A299900
Credit: @Harry-Jing

What the source asks: the entry defines a(n) as the number of nodes at graph distance exactly n from a node of the
second type in the net ftu, and conjectures (N. J. A. Sloane, from a gfun fit to the first terms; rewritten by
S. Kotlarz in 2026) that the generating function is A(x) = P(x)/Q(x) with the two explicit polynomials below,
Q of degree 53, equivalently that a(n) satisfies the corresponding linear recurrence for all large n. In the entry
this is only checked against the first 501 computed terms.

What this edition states: the conjecture itself, for every n, about the coordination sequence as the entry defines it:
A(x) Q(x) = P(x) in the ring of formal power series. It is the question itself, not a partial answer; the proof is our
own (the source contains only the numerical check).

What the earlier statement got wrong: it defined a(n) by the table of the 47 listed terms and proved that this table
is equal to itself; neither the net nor the conjectured generating function occurred in it.

Not covered: the explicit quasi-polynomial form of a(n) for n at least 5, which the entry deduces from P/Q, is not
restated, and nothing is said about A299898, the other type of node.

Conventions. The net is the one of the RCSR database (http://rcsr.net/nets/ftu, and its file RCSRnets-2019-06-01.cgd):
space group Fm-3m, cubic cell, node 1 at (0.05512, 0.13307, 0.21102), node 2 at (0.05512, 0.21102, 0.28898), and six
edges up to symmetry. All coordinates are multiplied by 100000, so that they are integers and the cell edge is 100000.
The operations of Fm-3m are the signed permutations of the three coordinates followed by a translation by half the
cell edge times an integer vector with even coordinate sum. The graph lives on all integer points; points that are not
nodes of the net are isolated, hence at infinite distance from the root, and are never counted. The offset is 0, as in
the entry, so a(0) = 1 counts the root.
-/

namespace OMA.S_oeis_a299900_c2

/-- A symmetry operation of the space group Fm-3m in units of 1/100000 of the cell edge: permute the coordinates by
`σ`, change signs by `s`, translate by `50000 • t`. It belongs to Fm-3m exactly when `t 0 + t 1 + t 2` is even. -/
def act (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (t : Fin 3 → ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => (s i : ℤ) * v (σ i) + 50000 * t i

/-- The first type of node of ftu. -/
def node1 : Fin 3 → ℤ := ![5512, 13307, 21102]

/-- The second type of node of ftu. -/
def node2 : Fin 3 → ℤ := ![5512, 21102, 28898]

/-- The six edges of ftu up to symmetry, in the order of the RCSR file. -/
def edges : List ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  [(node2, ![-5512, 21102, 28898]),
   (node1, node2),
   (node1, ![13307, 5512, 21102]),
   (node2, ![5512, 28898, 21102]),
   (node1, ![5512, 21102, 13307]),
   (node1, ![-5512, 13307, 21102])]

/-- `Bond v w`: some operation of Fm-3m carries one of the six listed edges to the edge from `v` to `w`. -/
def Bond (v w : Fin 3 → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (t : Fin 3 → ℤ), Even (t 0 + t 1 + t 2) ∧
    ∃ e ∈ edges, v = act σ s t e.1 ∧ w = act σ s t e.2

/-- The net ftu as a simple graph: `v` and `w` are adjacent when they are distinct and joined by a bond, in either
direction. -/
def ftu : SimpleGraph (Fin 3 → ℤ) := SimpleGraph.fromRel Bond

/-- The coordination sequence A299900: the number of nodes at graph distance exactly `n` from a node of the second
type. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {v : Fin 3 → ℤ | ftu.edist node2 v = (n : ℕ∞)}

/-- The coefficients of the conjectured numerator `P`, constant term first. -/
def P : List ℤ :=
  [1, 2, 2, 7, 12, 14, 23, 36, 44, 60, 81, 97, 119, 142, 164, 193, 216, 244, 280, 298, 316, 349, 362, 371, 397, 406,
   406, 413, 405, 397, 389, 366, 356, 341, 305, 286, 269, 228, 202, 186, 152, 128, 111, 88, 72, 53, 37, 31, 18, 10,
   12, 5, 0, 2, 1, -2, 0, 1]

/-- The coefficients of the conjectured denominator `Q`, constant term first. -/
def Q : List ℤ :=
  [1, -2, 3, -3, 3, -3, 4, -5, 6, -7, 8, -9, 9, -9, 9, -10, 10, -10, 9, -9, 9, -10, 10, -10, 9, -8, 7, -7, 8, -9, 10,
   -10, 10, -9, 9, -9, 10, -10, 10, -9, 9, -9, 9, -8, 7, -6, 5, -4, 3, -3, 3, -3, 2, -1]

/-- The polynomial with the given list of coefficients, constant term first, as a formal power series. -/
def ofCoeffs (l : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun n => l.getD n 0

/-- The generating function of the coordination sequence of ftu with respect to the second type of node is
`P(x) / Q(x)`. -/
theorem main : PowerSeries.mk (fun n => (a n : ℤ)) * ofCoeffs Q = ofCoeffs P := by sorry

end OMA.S_oeis_a299900_c2
