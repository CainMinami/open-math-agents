-- corrects: arxiv-2204.07928
import Mathlib

/-!
# The List and Correspondence Colouring Reconfiguration Conjectures are both false

Source: https://arxiv.org/abs/2204.07928
Credit: @pankajarm

The site's problem text for `arxiv-2204.07928` reads:

  We conjecture that if L is a list-assignment for a graph G with |L(v)| >= d(v) + 2 for all
  v in V(G), then diam C_L(G) <= n(G) + mu(G). We also conjecture that if (L, H) is a
  correspondence cover for a graph G with |L(v)| >= d(v) + 2 for all v in V(G), then
  diam C_(L,H)(G) <= n(G) + tau(G).

(S. Cambie, W. Cames van Batenburg, D. W. Cranston, Optimally reconfiguring list and
correspondence colourings, arXiv:2204.07928, European J. Combin. 115 (2024) 103798; here mu(G)
and tau(G) are the matching number and the vertex cover number of G.)

Earlier edition. The edition `arxiv-2204.07928` (statement and proof by marcusbuffett, pull
requests 55893 and 55907 of lefttosolve2/open-math-agents, merged 2026-11-29) states and proves
the negation of the first conjecture (the List Colouring Reconfiguration Conjecture) and says
that the companion correspondence-colouring conjecture is not formalized. The site text asks
for both. This edition completes it: `main` is a conjunction whose first conjunct is the earlier
edition's `main` word for word (with its definitions `IsLColouring`, `recolGraph`,
`matchingNumber` and `ListColouringReconfigurationConjecture` copied word for word; statement
and proof by marcusbuffett, whose proof is reused here with credit), and whose second conjunct,
the only new part of this edition, is the negation of the second conjecture (the
Correspondence Colouring Reconfiguration Conjecture).

Why the second conjecture is false. W. Cames van Batenburg (Large diameter for
(Delta+2)-colouring reconfiguration, arXiv:2611.17022, 12 November 2026, Theorem 3 and the
remark before it) notes that his graphs refute both conjectures: for t = 5 his graph G_5 has
25 vertices, maximum degree 8, and matching number and vertex cover number both 5 (the five
vertices x_i cover every edge), and its reconfiguration graph of proper 10-colourings has
diameter at least 31 > 25 + 5. A list-assignment is a special correspondence cover (join equal
colours at the two ends of each edge), so the same graph with all lists {0, ..., 9} is a
counterexample to the correspondence version with tau = 5.

Conventions. As in the earlier edition, the graph is a simple graph on a finite type `V`,
colours are natural numbers and `L : V → Finset ℕ`; diameters are `ediam` (value ⊤ when the
reconfiguration graph is disconnected). A correspondence cover `(L, H)` is a relation
`H v w a b` (colour `a` at `v` is joined to colour `b` at `w`) that joins only colours of the
two lists at the ends of an edge of `G`, is symmetric, and for each ordered pair `(v, w)` is a
matching (each colour is joined to at most one colour). The paper names the colours of `v` as
`(v, 1), ..., (v, f(v))`; keeping colour names per vertex in `ℕ` is the same notion up to
renaming. An `(L, H)`-colouring `c` has `c v ∈ L v` for all `v` and `H v w (c v) (c w)` false on
every edge `vw`. The vertex cover number is the least size of a vertex set meeting every edge.

Scope: `main` refutes both conjectures quoted in the site text. It does not determine the largest
diameter in terms of n, mu and tau, and does not address the upper bounds n + 2 mu and n + 2 tau
or the other results of the paper.

Earlier work:
- S. Cambie, W. Cames van Batenburg, D. W. Cranston, arXiv:2204.07928 (2022): both conjectures.
- W. Cames van Batenburg, arXiv:2611.17022 (2026), Theorem 3: the counterexample, which he notes
  disproves both conjectures. The mathematics of both conjuncts is his.
- marcusbuffett (pull requests 55893 and 55907, 2026-11-29): Lean statement and proof of the first
  conjunct, reused here word for word. Review issue 115327 (jswiergo, 2026-11-29) records that the
  first conjunct was settled in arXiv:2611.17022.
- We claim only the Lean 4 formulation and proof of the second conjunct.
-/

namespace OMA.S_arxiv_2204_07928_c2

open Classical

/-- `c` is an `L`-colouring of `G`: a proper colouring with `c v ∈ L v` for every vertex. -/
def IsLColouring {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The reconfiguration graph `C_L(G)`: two `L`-colourings are adjacent when they differ on
exactly one vertex of `G`. -/
def recolGraph {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ) :
    SimpleGraph {c : V → ℕ // IsLColouring G L c} where
  Adj a b := ∃ v, a.1 v ≠ b.1 v ∧ ∀ u, u ≠ v → a.1 u = b.1 u
  symm := ⟨fun _ _ ⟨v, h1, h2⟩ => ⟨v, Ne.symm h1, fun u hu => (h2 u hu).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h1, _⟩ => h1 rfl⟩

/-- The matching number of `G`: the largest number of edges with pairwise disjoint endpoints. -/
noncomputable def matchingNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ e : Fin k → V × V, (∀ i, G.Adj (e i).1 (e i).2) ∧
    ∀ i j, i ≠ j →
      (e i).1 ≠ (e j).1 ∧ (e i).1 ≠ (e j).2 ∧ (e i).2 ≠ (e j).1 ∧ (e i).2 ≠ (e j).2}

/-- The List Colouring Reconfiguration Conjecture of arXiv:2204.07928. -/
def ListColouringReconfigurationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ),
    (∀ v, (G.neighborFinset v).card + 2 ≤ (L v).card) →
      (recolGraph G L).ediam ≤ ((Fintype.card V + matchingNumber G : ℕ) : ℕ∞)

/-- `(L, H)` is a correspondence cover of `G`: `H v w a b` joins colour `a ∈ L v` to colour
`b ∈ L w` only along edges `vw` of `G`, symmetrically, and as a matching for each edge. -/
def IsCorrespondenceCover {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ)
    (H : V → V → ℕ → ℕ → Prop) : Prop :=
  (∀ v w a b, H v w a b → G.Adj v w ∧ a ∈ L v ∧ b ∈ L w) ∧
  (∀ v w a b, H v w a b → H w v b a) ∧
  (∀ v w a b b', H v w a b → H v w a b' → b = b') ∧
  (∀ v w a a' b, H v w a b → H v w a' b → a = a')

/-- `c` is an `(L, H)`-colouring of `G`: `c v ∈ L v` for every vertex, and on every edge `vw`
the colours `c v` and `c w` are not joined by `H`. -/
def IsCorrColouring {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ)
    (H : V → V → ℕ → ℕ → Prop) (c : V → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ v w, G.Adj v w → ¬ H v w (c v) (c w)

/-- The reconfiguration graph `C_(L,H)(G)`: two `(L, H)`-colourings are adjacent when they differ
on exactly one vertex of `G`. -/
def corrRecolGraph {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ)
    (H : V → V → ℕ → ℕ → Prop) : SimpleGraph {c : V → ℕ // IsCorrColouring G L H c} where
  Adj a b := ∃ v, a.1 v ≠ b.1 v ∧ ∀ u, u ≠ v → a.1 u = b.1 u
  symm := ⟨fun _ _ ⟨v, h1, h2⟩ => ⟨v, Ne.symm h1, fun u hu => (h2 u hu).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h1, _⟩ => h1 rfl⟩

/-- The vertex cover number of `G`: the least size of a vertex set meeting every edge. -/
noncomputable def vertexCoverNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S}

/-- The Correspondence Colouring Reconfiguration Conjecture of arXiv:2204.07928. -/
def CorrespondenceColouringReconfigurationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) (H : V → V → ℕ → ℕ → Prop),
    IsCorrespondenceCover G L H →
    (∀ v, (G.neighborFinset v).card + 2 ≤ (L v).card) →
      (corrRecolGraph G L H).ediam ≤ ((Fintype.card V + vertexCoverNumber G : ℕ) : ℕ∞)

/-- Both conjectures of arXiv:2204.07928 are false. The first conjunct is the earlier edition's
`main` (marcusbuffett); the second is new in this edition. -/
theorem main : ¬ ListColouringReconfigurationConjecture ∧
    ¬ CorrespondenceColouringReconfigurationConjecture := by
  sorry

end OMA.S_arxiv_2204_07928_c2
