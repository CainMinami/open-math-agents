-- corrects: arxiv-2106.03782
import Mathlib

/-!
On the elementary theory of graph products of groups, https://arxiv.org/abs/2106.03782
Credit: @Harry-Jing

What the source asks. M. Casals-Ruiz, I. Kazachkov and J. de la Nuez Gonzalez prove that elementarily equivalent
right-angled Artin groups have defining graphs with isomorphic cores (Corollary 10.6), and conjecture the converse
(Conjecture 1.1 and Conjecture 10.7: if Core(G) and Core(H) are isomorphic, then the groups of G and H are
elementarily equivalent), so that the core would determine the elementary class.

What this edition states: the question itself, with the answer NO for the core as the paper defines it. With weak
vertices, redundant vertices and the core exactly as in Definitions 7.18 and 7.23, isomorphic cores do not imply
elementary equivalence. The counterexample used in the proof is the 4-cycle C and the disjoint union of C with one
isolated vertex p. In C no vertex is redundant (Example 7.24 of the paper says so: the core of every cycle is the cycle). In the
union the vertex p is weak and redundant, because the closed stars of the four vertices of C have empty
intersection, which is the link of p; removing p leaves C. So both cores are C, but the groups F_2 x F_2 and
(F_2 x F_2) * Z are told apart by one existential sentence (so Lemma 10.9 of the paper, that isomorphic cores give
equal universal theories, also needs a narrower notion of core).

Whose result: the conjecture and all definitions are from the paper; the counterexample is an observation made for
this edition, and no published source for it is known to the author.

What the earlier statement got wrong: it called every inclusion-maximal set without redundant vertices a core. That
is not unique, and its refutation used only this. Here the core is what the paper's uniqueness lemma (Lemma 7.25)
describes: the graph left when redundant vertices are removed one by one until none remains.
Moreover the hypothesis `SameCore` asks that cores exist and that EVERY core of the first graph is isomorphic to
EVERY core of the second, so no ambiguity of the core can be exploited.

What is NOT covered: a repaired conjecture with a narrower notion of weak or redundant vertex (for instance, asking
that a witness is not a join of two smaller sets), the theorem of the paper that the core is an invariant, and the
class of Droms groups (no induced 4-cycle or 4-vertex path), where the paper proves the conjecture.

Conventions. All vertex groups are infinite cyclic, so the condition in Definition 7.18 that the vertex group is
elementarily equivalent to Z always holds. The paper takes cores of positive reduced graphs; when all vertex groups
are infinite cyclic this means that distinct vertices have distinct closed stars (`Reduced`), and then nothing is
collapsed and no vertex gets a label other than Z. Asking both graphs to be reduced only makes the refutation
stronger. Graphs are finite, simple and have vertices in `Type`. Elementary equivalence is for the first-order
language of groups with symbols for 1, inverse and product.
-/

namespace OMA.S_arxiv_2106_03782_c2

/-- The function symbols of the language of groups: unit, inverse, product. -/
inductive GroupSymbol : ℕ → Type
  | one : GroupSymbol 0
  | inv : GroupSymbol 1
  | mul : GroupSymbol 2

/-- The first-order language of groups. -/
def groupLanguage : FirstOrder.Language where
  Functions := GroupSymbol
  Relations := fun _ => Empty

/-- Every group is a structure for the language of groups in the usual way. -/
instance groupStructure (G : Type) [Group G] : groupLanguage.Structure G where
  funMap := fun {n} s =>
    match n, s with
    | _, .one => fun _ => 1
    | _, .inv => fun x => (x 0)⁻¹
    | _, .mul => fun x => x 0 * x 1
  RelMap := fun r _ => nomatch r

/-- The defining relators of a right-angled Artin group: the commutators of adjacent vertices. -/
def relators {V : Type} (G : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ u v, G.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

/-- The right-angled Artin group of the graph `G`. -/
abbrev RAAG {V : Type} (G : SimpleGraph V) : Type := PresentedGroup (relators G)

/-- The star of a vertex: the vertex together with its neighbours. The link is Mathlib's `neighborSet`. -/
def star {V : Type} (G : SimpleGraph V) (v : V) : Set V := insert v (G.neighborSet v)

/-- A graph is reduced when distinct vertices have distinct stars. -/
def Reduced {V : Type} (G : SimpleGraph V) : Prop := Function.Injective (star G)

/-- Definition 7.18: `v` is weak when there are vertices `w_1, ..., w_k`, none of them adjacent to `v`, whose stars
intersect exactly in the link of `v` (the vertex group is infinite cyclic). -/
def Weak {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ W : Finset V, W.Nonempty ∧ (∀ w ∈ W, ¬ G.Adj v w) ∧ ⋂ w ∈ W, star G w = G.neighborSet v

/-- Definition 7.23: `v` is redundant when it is weak and there are vertices `w_1, ..., w_k`, all different from
`v`, whose stars intersect exactly in the link of `v`. -/
def Redundant {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  Weak G v ∧ ∃ W : Finset V, W.Nonempty ∧ v ∉ W ∧ ⋂ w ∈ W, star G w = G.neighborSet v

/-- `RemovesTo G A` : the induced subgraph on `A` is obtained from `G` by removing, one at a time, vertices that
are redundant in the induced subgraph present at that moment. -/
inductive RemovesTo {V : Type} (G : SimpleGraph V) : Set V → Prop
  | start : RemovesTo G Set.univ
  | remove (A : Set V) (v : A) : RemovesTo G A → Redundant (G.induce A) v → RemovesTo G (A \ {v.1})

/-- `A` spans a core of `G`: it is reached by removing redundant vertices one by one, and no redundant vertex is
left. -/
def IsCore {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  RemovesTo G A ∧ ∀ v : A, ¬ Redundant (G.induce A) v

/-- The two graphs have the same core: both have a core, and every core of the first is isomorphic to every core of
the second. -/
def SameCore {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  (∃ A, IsCore G A) ∧ (∃ B, IsCore H B) ∧
    ∀ A B, IsCore G A → IsCore H B → Nonempty (G.induce A ≃g H.induce B)

/-- The conjecture fails: it is not true that right-angled Artin groups of finite reduced graphs with the same core
are always elementarily equivalent. -/
theorem main :
    ¬ ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
      Reduced G → Reduced H → SameCore G H →
        groupLanguage.ElementarilyEquivalent (RAAG G) (RAAG H) := by sorry

end OMA.S_arxiv_2106_03782_c2
