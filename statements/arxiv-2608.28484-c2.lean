-- corrects: arxiv-2608.28484
import Mathlib

/-!
# Log-concavity of the four-variable polynomial of an alternating link

Source: https://arxiv.org/abs/2608.28484 (version 1), Section 1.1, Conjecture 1.7: "Let K be an
alternating link, and given α ∈ ℤ⁴ let c_α denote the coefficient of x^α1 y^α2 z^α3 w^α4 in P_K.
Then for any such α and any i, j ∈ {1, 2, 3, 4}, we have c_α² ≥ c_(α+e_i-e_j) c_(α-e_i+e_j)."

**What was wrong.** The statement was an identity for the permanent of a matrix of sums, which
follows from distributivity. No link and no polynomial P_K appeared.

**What changed.** Conjecture 1.7 is stated for every alternating diagram. The other two conjectures
of the source, 1.1 (symmetry) and 1.6 (M-convex support), have a proof in a later preprint
(doi 10.5281/zenodo.25259893, December 2026), which leaves Conjecture 1.7 open.

Notes.
* As in Convention 2.1 of the source, links are oriented and not split. So an alternating diagram is
  connected. A diagram with n crossings is a plane map with n vertices of degree 4.
* At a crossing, drawn with both strands going up, the four ends are numbered counterclockwise:
  0 is top right, 1 is top left, 2 is bottom left and 3 is bottom right. The strand 0 goes from the
  end 2 to the end 0 and the strand 1 from the end 3 to the end 1. In a positive crossing the
  strand 0 is over, and in a negative crossing the strand 1 is over.
* `next` gives the edges of the diagram: it sends the strand that leaves a crossing to the strand
  at which it arrives.
* The corner k of a crossing lies between the ends k and k + 1. So 0 is the top corner and 2 is the
  bottom corner. The regions of the diagram are the orbits of corners under `step`. The diagram is
  planar if n - 2n + (number of regions) = 2 (Euler).
* The polynomial P_K is the weighted number of dimers of Section 4.2 (Theorem 2.8 gives the
  bijection with the spanning trees of Definition 4.1): two adjacent regions are deleted, each
  crossing chooses one of its corners, and each other region is chosen exactly once. By Lemma 3.2 a
  positive crossing has the weight 1/x at the top corner and 1/y at the bottom corner, a negative
  crossing z at the top and w at the bottom, and the other corners have the weight 1. There are n
  regions left, so it is enough that no region is chosen twice and no deleted region is chosen.
* P_K does not depend on the diagram and on the two regions (Theorem 4.2).
* The diagram without crossings has P = 1 and is not of interest. It is excluded by the count of
  regions.
* A program with these definitions gives the polynomial of the figure eight knot printed in the
  source, values that do not depend on the two regions, and no counterexample among many diagrams
  with at most 7 crossings.
-/

namespace OMA.S_arxiv_2608_28484_c2

/-- Oriented link diagrams with n crossings, as combinatorial data. -/
structure Diagram (n : ℕ) where
  /-- The edges: from a strand that leaves a crossing to a strand that arrives at a crossing. -/
  next : Equiv.Perm (Fin n × Fin 2)
  /-- The crossings that are positive. -/
  positive : Fin n → Prop

namespace Diagram

variable {n : ℕ} (D : Diagram n)

/-- The strand e.2 is the over strand at the crossing e.1. -/
def Over (e : Fin n × Fin 2) : Prop := D.positive e.1 ↔ e.2 = 0

/-- Along each edge the strand changes from over to under or from under to over. -/
def Alternating : Prop := ∀ e, D.Over (D.next e) ↔ ¬ D.Over e

/-- The diagram is connected. -/
def Connected : Prop :=
  ∀ a b : Fin n, Relation.ReflTransGen (fun c d => ∃ i : Fin 2, (D.next (c, i)).1 = d) a b

/-- The end at which the given strand leaves a crossing: 0 or 1. -/
def outEnd (e : Fin n × Fin 2) : Fin n × Fin 4 := (e.1, ![0, 1] e.2)

/-- The end at which the given strand arrives at a crossing: 2 or 3. -/
def inEnd (e : Fin n × Fin 2) : Fin n × Fin 4 := (e.1, ![2, 3] e.2)

/-- The other end of the edge that starts at the given end. -/
def across (d : Fin n × Fin 4) : Fin n × Fin 4 :=
  ![inEnd (D.next (d.1, 0)), inEnd (D.next (d.1, 1)),
    outEnd (D.next.symm (d.1, 0)), outEnd (D.next.symm (d.1, 1))] d.2

/-- The next corner of the same region: go along the edge at the end k, which has the corner k on
its left. At the other end k' the corner on the left is k' - 1, which is k' + 3 modulo 4. -/
def step (d : Fin n × Fin 4) : Fin n × Fin 4 := ((D.across d).1, (D.across d).2 + 3)

/-- The region at a corner, as the set of its corners. -/
def region (d : Fin n × Fin 4) : Set (Fin n × Fin 4) := {d' | ∃ m : ℕ, D.step^[m] d = d'}

/-- The diagram lies in the sphere: the Euler characteristic is 2. -/
def Planar : Prop := (Set.range D.region).ncard = n + 2

/-- The dimers, if the regions at the corners d and d + 1 of one crossing are deleted: each crossing
chooses a corner, no region is chosen twice, and the deleted regions are not chosen. -/
def IsDimer (d : Fin n × Fin 4) (s : Fin n → Fin 4) : Prop :=
  Function.Injective (fun c => D.region (c, s c)) ∧
    ∀ c, D.region (c, s c) ≠ D.region d ∧ D.region (c, s c) ≠ D.region (d.1, d.2 + 1)

/-- The exponents of x, y, z and w in the weight of a dimer. -/
noncomputable def exponent (s : Fin n → Fin 4) : Fin 4 → ℤ :=
  ![-({c | D.positive c ∧ s c = 0}.ncard : ℤ), -({c | D.positive c ∧ s c = 2}.ncard : ℤ),
    ({c | ¬ D.positive c ∧ s c = 0}.ncard : ℤ), ({c | ¬ D.positive c ∧ s c = 2}.ncard : ℤ)]

/-- The coefficient of x^(a 0) y^(a 1) z^(a 2) w^(a 3) in the polynomial P. -/
noncomputable def coefficient (d : Fin n × Fin 4) (a : Fin 4 → ℤ) : ℕ :=
  {s : Fin n → Fin 4 | D.IsDimer d s ∧ D.exponent s = a}.ncard

end Diagram

/-- The coefficients of the polynomial of an alternating link are log-concave in all the directions
e_i - e_j. -/
theorem main : ∀ (n : ℕ) (D : Diagram n), D.Connected → D.Planar → D.Alternating →
    ∀ (d : Fin n × Fin 4) (a : Fin 4 → ℤ) (i j : Fin 4),
      D.coefficient d (a + Pi.single i 1 - Pi.single j 1) *
        D.coefficient d (a - Pi.single i 1 + Pi.single j 1) ≤ D.coefficient d a ^ 2 := by
  sorry

end OMA.S_arxiv_2608_28484_c2
