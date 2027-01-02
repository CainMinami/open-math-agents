-- corrects: arxiv-1910.12109
import Mathlib

/-!
# Linear and exact Ramsey numbers for small forbidden induced subgraphs

Source: https://arxiv.org/abs/1910.12109 (Bogdan Alecu, Aistis Atminas,
Vadim Lozin, and Viktor Zamaraev, *Graph classes with linear Ramsey numbers*,
Sections 3, 4.1, 4.2, and 4.3).
Credit: @yhay81

## What is corrected and expanded

The parent formalization `statements/arxiv-1910.12109.lean` states only
Lemma 4 (`lem:k4-d`). This corrected edition states:

1. **Lemma 4 (`lem:k4-d`, parent verbatim):** every `(diamond, co-diamond)`-free
   graph containing an independent set of size 4 is bipartite.
2. **Lemma 5 (`lem:cd-bipartite`):** every co-diamond-free bipartite graph with
   at least one edge is either a simplex (each vertex has at most one non-neighbor
   in the opposite part of a bipartition) or of the form `K_{s,t} + K_1` (one
   isolated vertex whose deletion leaves a complete bipartite graph).
3. **Lemma 6 (`lem:finite-d`):** the maximum number of vertices in a finite
   `(diamond, co-diamond, K_4, anti-K_4)`-free graph is 9 (attained by the
   3 by 3 rook's graph).
4. **Theorem 4 (`thm:diamond`):** exact Ramsey numbers `R_A(a, b)` in the class
   `A` of `(diamond, co-diamond)`-free graphs for all `a, b ≥ 3`:
   `6` when `a = b = 3`, `10` when `a, b ∈ {4, 5}`, and `max (2a - 1) (2b - 1)`
   otherwise.
5. **Lemma 2 (`lem:k4`) and Lemma 3 (`lem:finite`):** every
   `(claw, co-claw)`-free graph containing an independent set of size 4 is
   `K_3`-free, and the maximum number of vertices in a finite
   `(claw, co-claw, K_4, anti-K_4)`-free graph is 9 (attained by the 3 by 3
   rook's graph).
6. **Theorem 5 (`thm:2k2`):** exact Ramsey numbers `R_A(a, b) = a + b` in the
   class `A` of `(2K_2, C_4)`-free graphs for all `a, b ≥ 3`.
7. **Lemma 1 (`lem:E`) and Theorem 2 (`thm:onlyif`, the "only if" direction of
   Conjecture 2):** for every `k ≥ 3`, the class of graphs with girth greater
   than `k` (no cycles of length `3` through `k`) does not have linear Ramsey
   numbers; consequently, any finitely defined hereditary class with linear
   Ramsey numbers must forbid a `P_3`-free graph, a co-`P_3`-free graph, a
   forest (acyclic graph), and a co-forest.

## Conventions and what is not covered

- `DiamondFree`, `CoDiamondFree`, and conjunct 1 match the parent
  `statements/arxiv-1910.12109.lean` verbatim (universe-polymorphic in `u`).
- `HasClique G p` and `HasIndep G q` use embeddings `Fin p ↪ V` and `Fin q ↪ V`.
- `IsClassRamsey A a b r` states both the upper bound (every graph in `A` on
  at least `r` vertices has a clique of size `a` or an independent set of size
  `b`) and sharpness (some graph in `A` on `r - 1` vertices has neither).
- Not covered: Conjectures 1 and 2 (open), Theorem 1 (Section 2), Theorem 3
  (`thm:claw`, which relies on an external `R_B(3, b)` formula), Sections
  4.4-4.6, and Section 5 (bipartite Ramsey numbers).
-/

universe u

namespace OMA.S_arxiv_1910_12109_c2

/-- An induced diamond has an edge with two distinct, nonadjacent common neighbors. -/
def DiamondFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, c ≠ d → G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → ¬ G.Adj c d → False

/-- A co-diamond is an induced subgraph on four vertices with exactly one edge. -/
def CoDiamondFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, c ≠ d → G.Adj a b → ¬ G.Adj a c → ¬ G.Adj a d →
    ¬ G.Adj b c → ¬ G.Adj b d → ¬ G.Adj c d → False

/-- A claw is an induced `K_{1,3}`. -/
def ClawFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c ∨ G.Adj b d ∨ G.Adj c d

/-- A co-claw is the complement of a claw. -/
def CoClawFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ClawFree Gᶜ

/-- Absence of an induced `2K_2` (two vertex-disjoint edges with no edge between them). -/
def TwoK2Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    G.Adj a b → G.Adj c d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- Absence of an induced `C_4`. -/
def C4Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    G.Adj a c ∨ G.Adj b d

/-- Presence of a clique of size `p`. -/
def HasClique {V : Type*} (G : SimpleGraph V) (p : ℕ) : Prop :=
  ∃ f : Fin p ↪ V, ∀ i j : Fin p, i ≠ j → G.Adj (f i) (f j)

/-- Presence of an independent set of size `q`. -/
def HasIndep {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ f : Fin q ↪ V, ∀ i j : Fin q, i ≠ j → ¬ G.Adj (f i) (f j)

/-- Exact class Ramsey number `R_A(a, b) = r` over finite graphs in `Type`. -/
def IsClassRamsey (A : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop) (a b r : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    A G → r ≤ Fintype.card V → HasClique G a ∨ HasIndep G b) ∧
  (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    A G ∧ Fintype.card V + 1 = r ∧ ¬ HasClique G a ∧ ¬ HasIndep G b)

/-- Linear Ramsey numbers in a class `A` of finite graphs. -/
def HasLinearRamsey (A : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∃ k : ℕ, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      A G → k * (p + q) ≤ Fintype.card V → HasClique G p ∨ HasIndep G q

/-- Absence of any (not necessarily induced) cycle of length `r` with `3 ≤ r ≤ k`. -/
def GirthGt {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ k →
    ¬ ∃ f : Fin r ↪ V, ∀ i j : Fin r,
      (i.val + 1) % r = j.val ∨ (j.val + 1) % r = i.val → G.Adj (f i) (f j)

/-- `G` contains `H` as an induced subgraph. -/
def ContainsInduced {V : Type} (G : SimpleGraph V) {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∃ f : Fin m ↪ V, ∀ i j : Fin m, G.Adj (f i) (f j) ↔ H.Adj i j

/-- `H` is `P_3`-free (equivalently, a disjoint union of cliques). -/
def IsP3Free {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∀ a b c : Fin m, a ≠ c → H.Adj a b → H.Adj b c → H.Adj a c

/-- Structural lemmas, exact Ramsey numbers for `(diamond, co-diamond)`-free and
`(2K_2, C_4)`-free graphs, and non-linearity criteria from arXiv:1910.12109. -/
theorem main :
    -- 1. Lemma 4 (lem k4-d, parent verbatim)
    (∀ {V : Type u} (G : SimpleGraph V), DiamondFree G → CoDiamondFree G →
      ∀ (f : Fin 4 ↪ V), (∀ i j, ¬ G.Adj (f i) (f j)) →
      G.IsBipartite) ∧
    -- 2. Lemma 5 (lem cd-bipartite)
    (∀ {V : Type u} (G : SimpleGraph V), CoDiamondFree G → G.IsBipartite →
      (∃ u v : V, G.Adj u v) →
      (∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
        (∀ a ∈ A, Set.Subsingleton {b ∈ B | ¬ G.Adj a b}) ∧
        (∀ b ∈ B, Set.Subsingleton {a ∈ A | ¬ G.Adj b a})) ∨
      (∃ (w : V) (A B : Set V),
        (∀ v : V, ¬ G.Adj w v) ∧
        w ∉ A ∧ w ∉ B ∧ Disjoint A B ∧ A ∪ B ∪ {w} = Set.univ ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
        (∀ a ∈ A, ∀ b ∈ B, G.Adj a b))) ∧
    -- 3. Lemma 6 (lem finite-d)
    ((∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DiamondFree G → CoDiamondFree G → ¬ HasClique G 4 → ¬ HasIndep G 4 →
      Fintype.card V ≤ 9) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      DiamondFree G ∧ CoDiamondFree G ∧ ¬ HasClique G 4 ∧ ¬ HasIndep G 4 ∧
      Fintype.card V = 9)) ∧
    -- 4. Theorem 4 (thm diamond)
    (∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
      IsClassRamsey (fun G => DiamondFree G ∧ CoDiamondFree G) a b
        (if a = 3 ∧ b = 3 then 6
         else if 4 ≤ a ∧ a ≤ 5 ∧ 4 ≤ b ∧ b ≤ 5 then 10
         else max (2 * a - 1) (2 * b - 1))) ∧
    -- 5. Lemma 2 (lem k4)
    (∀ {V : Type u} (G : SimpleGraph V), ClawFree G → CoClawFree G →
      HasIndep G 4 → ¬ HasClique G 3) ∧
    -- 6. Lemma 3 (lem finite)
    ((∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ClawFree G → CoClawFree G → ¬ HasClique G 4 → ¬ HasIndep G 4 →
      Fintype.card V ≤ 9) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      ClawFree G ∧ CoClawFree G ∧ ¬ HasClique G 4 ∧ ¬ HasIndep G 4 ∧
      Fintype.card V = 9)) ∧
    -- 7. Theorem 5 (thm 2k2)
    (∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
      IsClassRamsey (fun G => TwoK2Free G ∧ C4Free G) a b (a + b)) ∧
    -- 8. Lemma 1 (lem E) and Theorem 2 (thm onlyif)
    ((∀ k : ℕ, 3 ≤ k → ¬ HasLinearRamsey (fun G => GirthGt G k)) ∧
    (∀ M : Finset (Σ m : ℕ, SimpleGraph (Fin m)),
      HasLinearRamsey (fun G => ∀ H ∈ M, ¬ ContainsInduced G H.2) →
      (∃ H ∈ M, IsP3Free H.2) ∧
      (∃ H ∈ M, IsP3Free H.2ᶜ) ∧
      (∃ H ∈ M, H.2.IsAcyclic) ∧
      (∃ H ∈ M, H.2ᶜ.IsAcyclic))) := by
  sorry

end OMA.S_arxiv_1910_12109_c2
