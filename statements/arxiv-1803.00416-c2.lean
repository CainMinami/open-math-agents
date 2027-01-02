-- corrects: arxiv-1803.00416
import Mathlib

/-!
# Embeddability and quasi-isometric classification of partially commutative groups: the conjecture when one group is abelian

Source: https://arxiv.org/abs/1803.00416 (Montserrat Casals-Ruiz, March 2018)
Credit: @pankajarm

## The question
Conjecture of the paper: "Let Δ and Γ be simplicial graphs. If G(Δ) and G(Γ) are quasi-isometric, then
Δ < Γ^e and Γ < Δ^e." Here G(Γ) is the partially commutative group (right-angled Artin group) of the finite
graph Γ, Γ^e is its extension graph (vertices are the conjugates of the generators, edges join commuting
conjugates), and < between graphs means induced subgraph. The weaker question of the paper asks whether each
group embeds in the other. The paper proves the conjecture for the classes of n-trees and atomic graphs; the
general case is not settled here.

## What is stated
This is a PARTIAL result: the conjecture is proved for every pair of finite graphs such that at least one of the
two groups is abelian. The other group is an arbitrary partially commutative group, so its commutativity is a
conclusion and not a hypothesis. For finite graphs Δ and Γ whose groups are quasi-isometric, if G(Δ) or G(Γ) is
commutative, then the graphs Δ and Γ are isomorphic, the groups G(Δ) and G(Γ) are isomorphic, Δ is an induced
subgraph of Γ^e, and Γ is an induced subgraph of Δ^e. The last two clauses are the conclusion of the conjecture.

Conventions: the metric is the word metric of the canonical generators. Quasi-isometric means that some map
satisfies d(f x, f y) ≤ A d(x, y) + B and d(x, y) ≤ A d(f x, f y) + B with natural numbers A and B, and that every
element of the target is within B of the image; this is the usual notion with the constants rounded up. The
extension graph joins two distinct conjugates when they commute (no loops). Graphs may be empty.
Not covered: pairs in which both groups are non-abelian, which is the main part of the conjecture.

## How it is settled
A quasi-isometry compares the sizes of balls in both directions, up to constants. The ball of radius r in an abelian
partially commutative group on n generators has at most (2r+1)^n elements. Two distinct non-adjacent vertices give a
homomorphism onto a free group of rank 2, hence at least 2^r elements in the ball of radius r. So the second
group is abelian too. On m generators, products of powers of the generators with exponents 0 to s, told apart by the
abelianisation, give at least (s+1)^m elements of length at most m s, so the two numbers of generators agree.
Both graphs are then complete with the same number of vertices. The argument is the standard growth argument for
quasi-isometry invariance of the rank; the result itself is classical. The paper treats this case in its section on
elementary cases: it deduces from Gromov's theorem that a partially commutative group quasi-isometric to Z^n is isomorphic
to Z^n, and says that the conjecture holds trivially in the free abelian case. Only the Lean proof, which does not use
Gromov's theorem, is new.

## Earlier work
The parent statement for this id proves that an induced embedding of graphs induces an induced embedding of the
extension graphs, a routine step in the proof of a corollary; quasi-isometry does not occur in it. This was reported
in review issue 197049 by CydeWeys and confirmed by mradon1337 and jswiergo. The definitions of the group and
of the extension graph are taken over from the parent statement.
-/

namespace OMA.S_arxiv_1803_00416_c2

/-- The defining relations of the partially commutative group of `G`: adjacent vertices commute. -/
def relations {V : Type} (G : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ u v, G.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹}

/-- The partially commutative group (right-angled Artin group) of the graph `G`. -/
abbrev PCGroup {V : Type} (G : SimpleGraph V) := PresentedGroup (relations G)

/-- The canonical generator attached to the vertex `v`. -/
def generator {V : Type} (G : SimpleGraph V) (v : V) : PCGroup G := PresentedGroup.of v

/-- Word length for the canonical generators and their inverses: the least length of a word
(a list of pairs `(v, true)` for `v` and `(v, false)` for its inverse) that represents `g`. -/
noncomputable def wordLength {V : Type} {G : SimpleGraph V} (g : PCGroup G) : ℕ :=
  sInf {n | ∃ l : List (V × Bool), l.length = n ∧
    PresentedGroup.mk (relations G) (FreeGroup.mk l) = g}

/-- The word metric on the partially commutative group. -/
noncomputable def wordDist {V : Type} {G : SimpleGraph V} (x y : PCGroup G) : ℕ :=
  wordLength (x⁻¹ * y)

/-- The groups of `G` and `H` are quasi-isometric for their word metrics: there is a map that
distorts distances at most by a factor `A` and an additive constant `B`, in both directions,
and whose image comes within `B` of every element. -/
def QuasiIsometric {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : PCGroup G → PCGroup H) (A B : ℕ),
    (∀ x y, wordDist (f x) (f y) ≤ A * wordDist x y + B ∧
      wordDist x y ≤ A * wordDist (f x) (f y) + B) ∧
    ∀ h, ∃ x, wordDist (f x) h ≤ B

/-- The vertices of the extension graph: the conjugates of the canonical generators. -/
def ExtensionVertex {V : Type} (G : SimpleGraph V) :=
  {a : PCGroup G // ∃ v g, a = g⁻¹ * generator G v * g}

/-- The extension graph of `G`: two distinct conjugates of generators are joined when they
commute in the group. -/
def extensionGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (ExtensionVertex G) where
  Adj a b := a ≠ b ∧ Commute a.val b.val
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem main : ∀ (V W : Type) [Finite V] [Finite W] (Δ : SimpleGraph V) (Γ : SimpleGraph W),
    QuasiIsometric Δ Γ →
    ((∀ x y : PCGroup Δ, x * y = y * x) ∨ (∀ x y : PCGroup Γ, x * y = y * x)) →
    Nonempty (Δ ≃g Γ) ∧ Nonempty (PCGroup Δ ≃* PCGroup Γ) ∧
      Nonempty (Δ ↪g extensionGraph Γ) ∧ Nonempty (Γ ↪g extensionGraph Δ) := by
  sorry

end OMA.S_arxiv_1803_00416_c2
