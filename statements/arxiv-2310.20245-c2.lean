-- corrects: arxiv-2310.20245
import Mathlib

/-!
# Maximum t-matchings without given complete partite subgraphs: polynomial or NP-hard?

Source: https://arxiv.org/abs/2310.20245 (version 1), abstract: the problem of "finding a maximum
t-matching which excludes specified complete t-partite subgraphs, where t is a fixed positive
integer. The polynomial solvability of this generalized problem remains an open question." Section
1.2 names the class: an arbitrary family of t-regular complete partite subgraphs.

**What was wrong.** The statement was Claim 3.3, a step in the proof of Theorem 1.2 (the case of
edge-disjoint forbidden subgraphs). Polynomial time did not appear.

**What changed.** The open question is stated, for each fixed t ≥ 1: the problem can be solved in
polynomial time, or it is NP-hard. Each of the two answers settles the question, and neither can be
refuted by the other without P ≠ NP. So the statement is the disjunction.

Notes.
* A graph is given by the list of its edges, and a vertex is a natural number. Isolated vertices
  play no role. As in Section 2.1 of the source there are no loops, and parallel edges are allowed:
  an edge is a position in the list, and two positions can have the same ends. A t-matching is a set
  M of edges (each used at most once) such that each vertex is in at most t edges of M.
* The family of forbidden subgraphs is part of the input, as an explicit list (as in the source).
  Each one is a non-empty set of edges of the graph. It is t-regular and complete partite: two of
  its vertices are adjacent if and only if they are in different parts, and then by one edge. M must
  not contain all the edges of a forbidden subgraph.
* The decision problem is stated: is there such an M with at least k edges? If this is solved in
  polynomial time, then a maximum M is also found in polynomial time: delete edges one by one (with
  the forbidden subgraphs that contain them) as long as the maximum does not change.
* Strings. The symbols have two bits: `[true, d]` is a digit d, `[false, true]` is the end of a
  number and `[false, false]` is the end of a list. An instance is the number k, then the list of
  the edges of the graph, then for each forbidden subgraph the list of the positions of its edges
  (from 0). A string of another form is a no-instance. Valid strings can be recognised in
  polynomial time, because t is fixed.
* Polynomial time: a deterministic Turing machine in Mathlib's model, with finite alphabets. NP is
  defined with polynomial-time verifiers, and hardness with polynomial-time many-one reductions.
* By the source, the problem is NP-hard for forbidden copies of a connected t-regular graph that is
  not complete partite (Proposition 1.4).
-/

namespace OMA.S_arxiv_2310_20245_c2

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

/-- A list of numbers, then the symbol for the end of a list. -/
def encodeList (L : List ℕ) : List Bool := L.flatMap encodeNat ++ [false, false]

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

/-- The two ends of the edge at position i of the list E. -/
def ends (E : List (ℕ × ℕ)) (i : ℕ) : Sym2 ℕ := s((E.getD i (0, 0)).1, (E.getD i (0, 0)).2)

open Classical in
/-- The number of edges at the vertex v in the set S of positions. -/
noncomputable def degree (E : List (ℕ × ℕ)) (S : Finset ℕ) (v : ℕ) : ℕ :=
  (S.filter (fun i => v ∈ ends E i)).card

/-- S is the set of edges of a non-empty t-regular complete partite graph, without parallel edges.
The colouring c gives the parts. The vertices are those with an edge. -/
def IsRegularCompletePartite (t : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, ∀ j ∈ S, ends E i = ends E j → i = j) ∧
  (∀ v, (∃ i ∈ S, v ∈ ends E i) → degree E S v = t) ∧
  ∃ c : ℕ → ℕ, ∀ u v, (∃ i ∈ S, u ∈ ends E i) → (∃ i ∈ S, v ∈ ends E i) →
    ((∃ i ∈ S, ends E i = s(u, v)) ↔ c u ≠ c v)

/-- The string codes a number k, a graph, and a list of t-regular complete partite subgraphs, such
that some t-matching with at least k edges contains none of these subgraphs. -/
def RestrictedMatching (t : ℕ) (s : List Bool) : Prop :=
  ∃ (k : ℕ) (E : List (ℕ × ℕ)) (F : List (List ℕ)),
    s = encodeNat k ++ encodeEdges E ++ F.flatMap encodeList ∧
    (∀ p ∈ E, p.1 ≠ p.2) ∧
    (∀ H ∈ F, (∀ i ∈ H, i < E.length) ∧ IsRegularCompletePartite t E H.toFinset) ∧
    ∃ M : Finset ℕ, (∀ i ∈ M, i < E.length) ∧ k ≤ M.card ∧ (∀ v, degree E M v ≤ t) ∧
      ∀ H ∈ F, ¬ H.toFinset ⊆ M

/-- For each fixed t ≥ 1, the t-matching problem with forbidden t-regular complete partite subgraphs
is solved in polynomial time, or it is NP-hard. -/
theorem main : ∀ t : ℕ, 1 ≤ t → InP (RestrictedMatching t) ∨ NPHard (RestrictedMatching t) := by
  sorry

end OMA.S_arxiv_2310_20245_c2
