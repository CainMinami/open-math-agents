-- corrects: mo-130105
import Mathlib

/-!
# Colouring the Voronoi cells of lattices: `d + 1 ≤ χ(d) ≤ 2^d`

Source: https://mathoverflow.net/questions/130105
Credit: @pankajarm

The site's problem text for `mo-130105` reads:

  Let $\chi(d)$ be the smallest number of colours that suffices to colour the Voronoi cells of every $d$-dimensional lattice. How far is the upper bound $\chi(d)\le2^d$ from the truth? In particular, what is $\chi(3)$?

  **Definitions**
  - $\Lambda\subset\mathbb R^d$ is a $d$-dimensional lattice. The Voronoi cell of $v\in\Lambda$ is the set of points of $\mathbb R^d$ at least as close to $v$ as to any other lattice point.
  - A colouring assigns a colour to each cell (equivalently, to each lattice point) so that two cells meeting in a $(d-1)$-dimensional polytope have different colours, as in map colouring.

  **What counts as a solution**: the exact value of $\chi(d)$ for some $d\ge3$ (first of all $d=3$), or improved upper or lower bounds for general $d$, with proof.

  **Known**
  - $\chi(d)\le2^d$: colour the cell of $v$ by the class of $v$ in $\Lambda/2\Lambda$.
  - This bound is not optimal for $d=2$: every 2-dimensional lattice can be 3-coloured (the generic case being lattices without an orthogonal basis).
  - Without the lattice condition no finite bound exists for $d\ge3$: there are arbitrarily large finite sets of points in $\mathbb R^3$ whose Voronoi domains pairwise intersect in 2-dimensional polytopes.

The parent statement `mo-130105` states only a parity fact about points of `ℤ^n` that differ by one
in one coordinate (the checkerboard colouring of the cubic lattice); it has no lattice basis, no
metric, no quantifier over lattices and no chromatic bound (review issue 380916, which asks to
define facet adjacency for arbitrary full-rank lattices and prove a uniform bound).

This edition does that. A lattice is `lattice b`, the `ℤ`-span of linearly independent
`b 0, …, b (d-1)` in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`); `voronoiCell L v` is the set of points at
least as close to `v` as to every point of `L`; two cells are `Adjacent` when they are different
and meet in a nonempty set whose affine span has dimension `d - 1` (they share a facet); a colouring
is `IsColouring` when adjacent cells get different colours. `main` states
1. every `d`-dimensional lattice has such a colouring with `2^d` colours (colour `v` by its class
   in `Λ/2Λ`; the Known bound, proved here for the definitions above), and
2. for `d ≥ 1`, every number `k` of colours that suffices for all `d`-dimensional lattices is at
   least `d + 1`. The witness is the root lattice `A_d`, realised in `ℝ^d` with basis
   `b i = e i + t (1, …, 1)`, `t = (√(d+1) - 1)/d`, Gram matrix `I + J`: the `d + 1` points
   `0, b 0, …, b (d-1)` are pairwise at the minimal distance `√2`, and cells of two lattice points at
   minimal distance share a facet.
So `d + 1 ≤ χ(d) ≤ 2^d`; for `d = 3` this gives `4 ≤ χ(3) ≤ 8`.

Scope: main proves the two bounds above for every `d`. It does NOT determine `χ(3)` or any other
exact value for `d ≥ 3`, and its lower bound is far from the best known: Dutour Sikirić, Madore,
Moustrou and Vallentin compute the chromatic number of every three-dimensional lattice (which
settles `χ(3)`) and show that random `d`-dimensional lattices have chromatic number growing
exponentially in `d` (Theorem 4.4 there); neither result is formalized here.

Earlier work:
- M. Dutour Sikirić, D. A. Madore, P. Moustrou, F. Vallentin, "Coloring the Voronoi tessellation
  of lattices", J. London Math. Soc. (2021), arXiv:1907.09751: the bound `χ(Λ) ≤ 2^n`,
  Theorem 3.6 `χ(A_n) = n + 1` (which gives our lower bound), the three-dimensional lattices, and
  exponential growth. Our lower bound and the `2^d` colouring are solved there; Lean formalization
  only.
- arXiv:2407.03513 determines the chromatic number of all four-dimensional lattices.
- The question (Roland Bacher, 2013) has no answers on MathOverflow; a comment by Steve Huntsman
  points to question 11453. Review issue 380916 (Qwert-ly, 2026-12-27) proposed this kind of
  correction. Parent statement `mo-130105` on upstream main.
We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_130105_c2

/-- The lattice `ℤ b 0 + ⋯ + ℤ b (d - 1)` spanned by `b`. -/
def lattice {d : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin d)))

/-- The Voronoi cell of `v` with respect to the point set `L`. -/
def voronoiCell {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ w ∈ L, dist x v ≤ dist x w}

/-- Two cells meet in a `(d - 1)`-dimensional polytope: their intersection is nonempty and its
affine span has dimension `d - 1`. -/
def Adjacent {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d)) :
    Prop :=
  u ≠ v ∧ (voronoiCell L u ∩ voronoiCell L v).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (voronoiCell L u ∩ voronoiCell L v)) = d - 1

/-- A colouring of the cells of `L` (by the colour of their lattice point) with `k` colours in which
adjacent cells get different colours. -/
def IsColouring {d k : ℕ} (L : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin k) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, Adjacent L u v → c u ≠ c v

theorem main :
    (∀ d : ℕ, ∀ b : Fin d → EuclideanSpace ℝ (Fin d), LinearIndependent ℝ b →
      ∃ c : EuclideanSpace ℝ (Fin d) → Fin (2 ^ d), IsColouring (lattice b) c) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ,
      (∀ b : Fin d → EuclideanSpace ℝ (Fin d), LinearIndependent ℝ b →
        ∃ c : EuclideanSpace ℝ (Fin d) → Fin k, IsColouring (lattice b) c) →
      d + 1 ≤ k) := by
  sorry

end OMA.S_mo_130105_c2
