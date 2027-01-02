-- corrects: mo-180297
import Mathlib

/-!
A counterexample family for https://mathoverflow.net/questions/180297.

Use the annular closure of a two-strand braid with n identical crossings,
n odd and at least three. Following a strand switches radial position each
sector, so the closure is a knot. Number the sectors cyclically. The outer
edge from i to i+1 leaves the overpass and enters the underpass. The inner
edge leaves the underpass and enters the next overpass. Choose handedness
and traversal so the outgoing under-colour is the over-colour acting on
the incoming under-colour. At each inner edge entering i we may insert
one fixed kind of small R1 curl towards the central region.

The unbounded face still has the original n-gon as boundary. Each of its
edges is distinguished at its two ends by over versus under. Thus even
without an orientation on the knot, a planar isotopy must preserve the
directed outer cycle, hence act by a cyclic shift. The inner edges and
their curls are then forced by continuation through the crossings.
Conversely each matching shift is realized by rotation of the plane.
This gives an exact planar equivalence test for these diagrams.

It suffices to refute path independence on this family using R1 moves
and planar isotopies alone. Colours are stored at the overpasses.
The inner edge entering i has colour c i throughout, including the curl
by quandle idempotence. Thus R1 preserves precisely these coordinates.
-/

namespace OMA.S_mo_180297_c2
open scoped Quandles

variable {n : ℕ} [NeZero n] {Q : Type} [Quandle Q]

structure Colored (n : ℕ) [NeZero n] (Q : Type) [Quandle Q] where
  curl : ZMod n → Bool
  c : ZMod n → Q
  crossing : ∀ i, c (i + 1) = c i ◃ c (i - 1)

def Planar (a b : Colored n Q) : Prop :=
  ∃ k : ZMod n, (∀ i, b.curl i = a.curl (i + k)) ∧
    (∀ i, b.c i = a.c (i + k))

def R1 (a b : Colored n Q) : Prop :=
  a.c = b.c ∧ ∃ j, a.curl j ≠ b.curl j ∧ ∀ i, i ≠ j → a.curl i = b.curl i

def Transport (a b : Colored n Q) : Prop :=
  Relation.ReflTransGen (fun x y => R1 x y ∨ Planar x y) a b

theorem main :
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → Odd n →
    ∀ (Q : Type) [Quandle Q] (a b d : Colored n Q),
      Transport a b → Transport a d → b.curl = d.curl → Planar b d := by sorry

end OMA.S_mo_180297_c2
