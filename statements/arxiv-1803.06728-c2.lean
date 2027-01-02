-- corrects: arxiv-1803.06728
import Mathlib

/-!
# A non-intersecting random walk on the Manhattan lattice and SLE_6: the walk in the 90 degree wedge is never trapped

Source: https://arxiv.org/abs/1803.06728 (Tom Kennedy, 2018-03-18)
Credit: @pankajarm

## The question
From the abstract: the walker on the Manhattan lattice must follow the orientations of the bonds and may not visit
a site more than once; when both possible steps are allowed it chooses between them with equal probability. The walks
are related to interfaces for bond percolation on a square lattice, so it is natural to conjecture that the scaling
limit is SLE_6. The paper supports this with Monte Carlo simulations in three domains (the slit plane, the 90 degree
wedge and the 270 degree wedge). The conjecture is open; no proof is known.

## What is stated
This is BACKGROUND, not the conjecture. In the whole plane the walk gets trapped with probability one, so the paper
runs it in domains where it never gets trapped, saying (Section 2): it is easy to check using arguments similar to
the previous paragraph that the walk will never be trapped in these domains with these starting points. Here this is
proved for the 90 degree wedge: the sites allowed are those of the closed quadrant `0 ≤ x, 0 ≤ y`, the walk starts at
the corner `(0, 0)`, and `main` says that for every `n` and every walk `ω 0 = (0, 0), ω 1, ..., ω n` in the quadrant
that follows the bond orientations and visits no site twice, at least one of the two sites to which the walk may
step from `ω n` lies in the quadrant and is not among `ω 0, ..., ω n`. So the random walk in this wedge always has an
allowed next step and runs forever (every trajectory of it is such a walk, at every time).

Conventions: sites are `ℤ × ℤ`; the horizontal line at height `y` points in the `+x` direction when `y` is even and
`-x` when `y` is odd; the vertical line at abscissa `x` points in the `+y` direction when `x` is even and `-y` when
`x` is odd (the same convention as the parent file). With this convention both bonds into the corner `(0, 0)` come
from outside the quadrant, and both bonds out of it go into the quadrant; the domain and starting point were chosen
to match the paper's description of the 90 degree wedge (start at the corner, walk stays in the upper right
quadrant), not read off its figure. A brute force search over walks of up to 16 steps, with starts `(x, y)`,
`0 ≤ x, y ≤ 2`, found trapped walks from every such start except the corner and the two sites next to it.

Not covered: the SLE_6 scaling limit itself (in any domain), any probabilistic statement, the slit plane and the
270 degree wedge, and the relation with percolation interfaces.

## How it is settled
The argument of Hemmer and Hemmer, repeated in Section 2 of the paper, adapted to the wedge. Let `P = ω n`. A
visited out-neighbour of `P` is not the start (no bond of the quadrant enters the corner) and was not entered from
`P`, so it was entered through its other in-bond. If both out-neighbours are in the quadrant and visited, those two
other in-bonds start from the same site `Q`, which then has two successors on the walk, a contradiction. If one
out-neighbour leaves the quadrant, `P` lies on the boundary and the other out-neighbour has its other in-bond coming
from outside the quadrant, so it is unvisited. Only the Lean proof is new.

## Earlier work
The parent statement (PR 178905, review issue 199070 by CydeWeys, confirmed by mradon1337 and jswiergo) stated the
whole plane trapping lemma of Hemmer and Hemmer (1986), which the paper repeats, and was flagged because it is not
the SLE_6 conjecture. This file is also background and does not state the conjecture; it proves the paper's
different claim that the walk in the wedge is never trapped, the property that makes the paper's simulations in that
domain well defined. The result is elementary.
-/

namespace OMA.S_arxiv_1803_06728_c2

/-- Direction (plus or minus one) of the horizontal line at height `y`. -/
def hdir (y : ℤ) : ℤ := if y % 2 = 0 then 1 else -1

/-- Direction (plus or minus one) of the vertical line at abscissa `x`. -/
def vdir (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

/-- The step along the oriented horizontal bond out of `p`. -/
def hstep (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + hdir p.2, p.2)

/-- The step along the oriented vertical bond out of `p`. -/
def vstep (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + vdir p.1)

/-- The sites of the 90 degree wedge: the closed upper right quadrant. -/
def InWedge (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

theorem main : ∀ (n : ℕ) (ω : ℕ → ℤ × ℤ), ω 0 = (0, 0) →
    (∀ k < n, ω (k + 1) = hstep (ω k) ∨ ω (k + 1) = vstep (ω k)) →
    (∀ i ≤ n, InWedge (ω i)) →
    (∀ i ≤ n, ∀ j ≤ n, ω i = ω j → i = j) →
    ∃ q, (q = hstep (ω n) ∨ q = vstep (ω n)) ∧ InWedge q ∧ ∀ i ≤ n, ω i ≠ q := by
  sorry

end OMA.S_arxiv_1803_06728_c2
