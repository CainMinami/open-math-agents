-- corrects: arxiv-2206.03323
import Mathlib

/-!
Fully reducible simple Venn diagrams, https://arxiv.org/abs/2206.03323
Credit: @Harry-Jing

What the source asks. M. Farrokhi D. G., Fully reducible simple Venn diagrams, Conjecture 1: if V is a simple
m-dimensional n-Venn diagram with n at most m + 1, then V is fully reducible, that is, every subfamily of V is again a
Venn diagram.

What this edition states (the question itself, with its answer): the conjecture is false, already for diagrams in the
Euclidean space R^m itself. The counterexample behind the proof has m = 3 and n = 4 = m + 1. With
M = 3(|x| + |y| + |z|), its surfaces are the boundaries of the four bounded convex bodies
K1: M + |z| < 1,   K2: M + |x| + |y| < 1,   K3: M - 2y < 1,   K4: M - 2z < 1.
K1 is flat and K2 is tall, so their boundaries cross in two disjoint circles, at z > 0 and at z < 0; K3 and K4 cut
like the half-spaces y > 0 and z > 0. All 16 regions are connected, 15 are open balls and one is the exterior of a
ball; the pairwise intersections are two disjoint circles for (K1, K2) and one circle for each other pair; the triple
intersections have 4, 2, 2 and 0 points, and no point is common to all four. But the part of K2 outside K1
consists of two separate caps, so the pair (K1, K2) is not a Venn diagram, and the whole is not fully reducible.
Whose result: the conjecture is Farrokhi's; the counterexample is this contribution's own.

What the earlier statement got wrong: it let the ambient space be a closed cube and the surfaces run along its frame,
and its disproof used only that frame. Here the ambient space is R^m, without boundary, so that effect cannot occur.

Not covered: for which pairs (m, n) the conjecture does hold (for m = 2 the source derives it, for n at most 3, from a
known edge count), and Conjectures 2 to 4 of the paper.

Conventions. An m-surface is a subset homeomorphic to the unit sphere of R^m, of dimension m - 1; for m = 0 that sphere
is empty, which is the source's convention for m at most 0. Interior and exterior of a surface are the union of the
bounded, respectively unbounded, components of its complement. The source's `can be transformed continuously to` is read
as `is homeomorphic to`. A union of finitely many surfaces may be the union of none, that is, empty, as in the
usual meaning of general position; the counterexample uses this once, for the triple K1, K2, K4. The source also allows a bounded rectangle as underlying space; since the
answer is negative, the space R^m is enough. Surfaces are indexed by Fin n, that is, from 0.
-/

namespace OMA.S_arxiv_2206_03323_c2

/-- The Euclidean space `R^m`. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A `k`-surface in `R^m`: a subset homeomorphic to the unit sphere of `R^k` (a sphere of dimension `k - 1`).
For `k = 0` the unit sphere is empty, so that a `0`-surface is the empty set, as in the source. -/
def IsSurface {m : ℕ} (k : ℕ) (S : Set (E m)) : Prop :=
  Nonempty (S ≃ₜ Metric.sphere (0 : E k) 1)

/-- The interior of a surface `S`: the points whose component in the complement of `S` is bounded. -/
def inside {m : ℕ} (S : Set (E m)) : Set (E m) :=
  {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- The exterior of a surface `S`: the points whose component in the complement of `S` is unbounded. -/
def outside {m : ℕ} (S : Set (E m)) : Set (E m) :=
  {x | x ∉ S ∧ ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- The region of the family `S` with sign vector `s`: inside `S i` when `s i = true`, outside when `s i = false`. -/
def region {m : ℕ} {ι : Type} (S : ι → Set (E m)) (s : ι → Bool) : Set (E m) :=
  {x | ∀ i, x ∈ if s i = true then inside (S i) else outside (S i)}

/-- `A` is a union of finitely many `k`-surfaces. -/
def IsFiniteUnionOfSurfaces {m : ℕ} (k : ℕ) (A : Set (E m)) : Prop :=
  ∃ F : Finset (Set (E m)), (∀ T ∈ F, IsSurface k T) ∧ A = ⋃ T ∈ F, T

/-- Definition 2.1 of the source: `m`-surfaces such that each of the `2 ^ n` regions is nonempty, connected and
homeomorphic to the interior or to the exterior of an `m`-surface, and such that any two of them intersect in a
union of finitely many `(m - 1)`-surfaces. -/
def IsVennDiagram {m : ℕ} {ι : Type} (S : ι → Set (E m)) : Prop :=
  (∀ i, IsSurface m (S i)) ∧
  (∀ s : ι → Bool, IsConnected (region S s) ∧
    ∃ T : Set (E m), IsSurface m T ∧
      (Nonempty (region S s ≃ₜ inside T) ∨ Nonempty (region S s ≃ₜ outside T))) ∧
  (∀ i j, i ≠ j → IsFiniteUnionOfSurfaces (m - 1) (S i ∩ S j))

/-- Definition 2.2 of the source: a Venn diagram is simple when any `k` of its surfaces intersect in a union of finitely
many `(m - k + 1)`-surfaces (so the intersection is empty when `k` is at least `m + 1`). -/
def IsSimpleVennDiagram {m n : ℕ} (S : Fin n → Set (E m)) : Prop :=
  IsVennDiagram S ∧
  ∀ W : Finset (Fin n), W.Nonempty → IsFiniteUnionOfSurfaces (m + 1 - W.card) (⋂ i ∈ W, S i)

/-- Definition 2.3 of the source: every (nonempty) subfamily is again a Venn diagram. -/
def IsFullyReducible {m n : ℕ} (S : Fin n → Set (E m)) : Prop :=
  ∀ W : Finset (Fin n), W.Nonempty → IsVennDiagram (fun i : W => S i)

/-- Conjecture 1 of the source is false. -/
theorem main :
    ¬ ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → n ≤ m + 1 →
      ∀ S : Fin n → Set (E m), IsSimpleVennDiagram S → IsFullyReducible S := by sorry

end OMA.S_arxiv_2206_03323_c2
