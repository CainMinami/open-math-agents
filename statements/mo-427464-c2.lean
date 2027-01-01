-- corrects: mo-427464
import Mathlib

/-!
# Counting gauge classes of G-connections on a finite connected graph (MathOverflow 427464)

Source: https://mathoverflow.net/questions/427464 (Andrea B, G graph connections for finite groups G,
asked 2022-07-28)
Credit: @pankajarm

The source asks whether G-graph connections on finite graphs, for finite groups G, have been
classified in a purely combinatorial setting. The site text reads: Classify G-graph connections on a
finite graph for a finite group G in a purely combinatorial setting, or give references where this is
done. Under What counts as a solution it accepts a combinatorial classification (or count) of the
classes for finite Γ and G with proof, or an exact reference.

Conventions. A graph is given by finite types `V` (vertices) and `E` (edges) with source and target
maps `s t : E → V`; loops and multiple edges are allowed. A connection is `A : E → G` (the reversed edge
carries the inverse element). Two connections are gauge equivalent, `gaugeRel V E G s t A B`, if
`B e = (g (s e))⁻¹ * A e * g (t e)` for some `g : V → G`; this is the convention of the earlier edition,
and the relation is an equivalence, so `Quot (gaugeRel V E G s t)` is the set of gauge classes.
`Walk` is copied word for word from the earlier edition; it gives undirected walks, and the graph is
connected when any two vertices are joined by a walk. `simConj G b` is simultaneous conjugacy of
`b`-tuples of elements of `G`. `Subgroup.centralizer {g}` is the centralizer of `g`.

main says, for a finite group `G` and a connected finite graph with at least one vertex, with cycle
rank `b = |E| - |V| + 1`:
1. (number of gauge classes) * |G| = sum over g in G of |C_G(g)| ^ b, in ℚ with an integer exponent;
2. `|V| ≤ |E| + 1`, so the cycle rank `b` is a natural number;
3. the number of gauge classes equals the number of orbits of `G` acting on `G ^ b` by simultaneous
   conjugation, that is, the number of conjugacy classes of homomorphisms from the free group of rank
   `b` to `G`.

Scope: main counts the gauge classes on a connected finite graph (on a disconnected graph the classes
are the product of those of its components, which main does not state). It gives the number of classes
and an equinumerosity with the orbits of `G` on `G ^ b`; it does not state an explicit bijection (the
holonomies around the fundamental cycles of a spanning tree give one) or the count for graphs without
vertices.

Earlier edition. statements/mo-427464.lean (statement by @max-otc, pull request 104263, merged
2026-11-30; proof by @max-otc, pull request 104427, merged 2026-12-01) proves that two connections are
gauge equivalent exactly when, at every vertex, their holonomies around all closed walks are
simultaneously conjugate. It was flagged (review issue 190922, 2026-12-04) as not the question. This
edition does not restate that criterion; it states the count.

Earlier work. The MathOverflow question has no answers and no comments (read 2027-01-01). Matteo
Cavaleri and Alfredo Donno, On cospectrality of gain graphs, arXiv:2111.12428 (2021-11-24),
https://arxiv.org/abs/2111.12428 , prove the holonomy criterion and state that the number of switching
equivalence classes on a graph with n vertices and m edges equals the number of simultaneous conjugacy
classes of G^(m-n+1), which is item 3. Item 1 follows from item 3 (or directly) by Burnside's lemma, a
routine step; item 2 is the classical bound on the cycle rank of a connected graph. This edition is a
Lean formalization only; GitHub code search (2027-01-01) found no earlier Lean proof of the count.
-/

namespace OMA.S_mo_427464_c2

inductive Walk {V E : Type} (src dst : E → V) : V → V → Type
  | nil (v : V) : Walk src dst v v
  | edge (e : E) : Walk src dst (src e) (dst e)
  | append {x y z} : Walk src dst x y → Walk src dst y z → Walk src dst x z
  | reverse {x y} : Walk src dst x y → Walk src dst y x

/-- Gauge equivalence of connections, in the convention of the earlier edition: `B` is obtained
from `A` by the gauge transformation `g : V → G`. -/
def gaugeRel (V E G : Type) [Group G] (s t : E → V) (A B : E → G) : Prop :=
  ∃ g : V → G, ∀ e, B e = (g (s e))⁻¹ * A e * g (t e)

/-- Simultaneous conjugacy of `b`-tuples of elements of `G`. -/
def simConj (G : Type) [Group G] (b : ℕ) (x y : Fin b → G) : Prop :=
  ∃ c : G, ∀ i, y i = c⁻¹ * x i * c

theorem main : ∀ (V E G : Type) [Fintype V] [Fintype E] [Fintype G] [Group G] (s t : E → V),
    Nonempty V → (∀ x y : V, Nonempty (Walk s t x y)) →
    (Nat.card (Quot (gaugeRel V E G s t)) : ℚ) * Fintype.card G =
        ∑ g : G, (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℚ) ^
          ((Fintype.card E : ℤ) - Fintype.card V + 1) ∧
      Fintype.card V ≤ Fintype.card E + 1 ∧
      Nat.card (Quot (gaugeRel V E G s t)) =
        Nat.card (Quot (simConj G (Fintype.card E + 1 - Fintype.card V)))
 := by
  sorry

end OMA.S_mo_427464_c2
