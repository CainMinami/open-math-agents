-- corrects: arxiv-2501.08735
import Mathlib

/-!
# Disconnected Perfect Matching on bipartite graphs of radius 3

Source: https://arxiv.org/abs/2501.08735 (version 1), Section 5, Open Problem 1: "What is the
computational complexity of Matching Cut and Disconnected Perfect Matching for bipartite graphs of
radius 3?" The abstract speaks of the two open cases for Disconnected Perfect Matching, radius 2
(solved there, Corollary 17) and radius 3.

**What was wrong.** The statement was an observation of Section 2, that large cliques and bicliques
have one colour in each red-blue d-colouring. Its proof is a short count.

**What changed.** The open case of Disconnected Perfect Matching is stated: the problem is solved in
polynomial time, or it is NP-hard. Each of the two answers settles the question, and neither can be
refuted by the other without P ≠ NP. So the statement is the disjunction. The problem is in NP, so
NP-hard means NP-complete here.

Notes.
* Disconnected Perfect Matching: does the graph have a perfect matching that contains a matching
  cut? A matching cut is a matching that consists of all the edges between S and its complement,
  for some set S of vertices that is not empty and not everything.
* The radius is 3: some vertex has distance at most 3 to all vertices, and no vertex has distance
  at most 2 to all vertices. Radius at most 2 is solved in polynomial time, so radius at most 3
  gives an equivalent question. A graph with a radius is connected.
* Strings. The symbols have two bits: `[true, d]` is a digit d, `[false, true]` is the end of a
  number and `[false, false]` is the end of a list. An instance is the number n of vertices, then
  the list of the edges between the vertices 0, ..., n - 1. A string of another form, or a graph
  that is not bipartite of radius 3, is a no-instance. This can be tested in polynomial time.
* Polynomial time: a deterministic Turing machine in Mathlib's model, with finite alphabets. NP is
  defined with polynomial-time verifiers, and hardness with polynomial-time many-one reductions.
* By the source, the problem is NP-complete for bipartite graphs of radius 4. The same question for
  Matching Cut is a different problem and is not stated here.
-/

namespace OMA.S_arxiv_2501_08735_c2

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- A natural number: its binary digits, then the symbol for the end of a number. -/
def encodeNat (a : ℕ) : List Bool := (Nat.bits a).flatMap digit ++ [false, true]

/-- A list of edges: the two ends of each edge, then the symbol for the end of a list. -/
def encodeEdges (L : List (ℕ × ℕ)) : List Bool :=
  (L.flatMap fun p => encodeNat p.1 ++ encodeNat p.2) ++ [false, false]

/-- A language (a decision problem on binary strings) is decided in polynomial time. -/
def InP (A : List Bool → Prop) : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧ ∀ s, A s ↔ g s = [true]

/-- The string coding the pair `(s, c)`: the digits of `s`, end, then `c`. -/
def pairCode (s c : List Bool) : List Bool :=
  s.flatMap digit ++ [false, true] ++ c

/-- `A` is in NP: a polynomial-time verifier accepts some certificate of polynomial length exactly
for the strings of `A`. -/
def InNP (A : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ s, A s ↔ ∃ c : List Bool, c.length ≤ p.eval s.length ∧ V (pairCode s c)

/-- `B` is NP-hard: every language in NP reduces to it by a polynomial-time many-one reduction. -/
def NPHard (B : List Bool → Prop) : Prop :=
  ∀ A : List Bool → Prop, InNP A →
    ∃ f : List Bool → List Bool, PolyTimeFun f ∧ ∀ s, A s ↔ B (f s)

/-- The graph on the vertices 0, ..., n - 1 with the edges of the list. -/
def graphOf (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ((u : ℕ), (v : ℕ)) ∈ L

/-- The graph is connected and has radius 3. -/
def HasRadiusThree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ (∃ v, ∀ u, G.dist v u ≤ 3) ∧ ∀ v, ∃ u, 3 ≤ G.dist v u

/-- Some perfect matching contains all the edges between a set S and its complement, where S and its
complement are not empty. -/
def HasDisconnectedPerfectMatching {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ M : G.Subgraph, M.IsPerfectMatching ∧
    ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, G.Adj u v → M.Adj u v

/-- The string codes a bipartite graph of radius 3 with a disconnected perfect matching. -/
def DisconnectedPerfectMatching (s : List Bool) : Prop :=
  ∃ (n : ℕ) (L : List (ℕ × ℕ)),
    s = encodeNat n ++ encodeEdges L ∧ (∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    (graphOf n L).Colorable 2 ∧ HasRadiusThree (graphOf n L) ∧
    HasDisconnectedPerfectMatching (graphOf n L)

/-- Disconnected Perfect Matching on bipartite graphs of radius 3 is solved in polynomial time, or
it is NP-hard. -/
theorem main : InP DisconnectedPerfectMatching ∨ NPHard DisconnectedPerfectMatching := by
  sorry

end OMA.S_arxiv_2501_08735_c2
