-- corrects: arxiv-1901.01420
import Mathlib

/-!
Some Baire category properties of topological groups, https://arxiv.org/abs/1901.01420
Authors: Taras Banakh, Olena Hryniv

Question (abstract): is each Choquet topological group strong Choquet?

Partial answer: `main` proves that a topological group G is strong Choquet, hence also Choquet, in each of the
following cases:
(1) G is locally compact;
(2) the identity of G has a neighborhood W that is relatively feebly compact: every decreasing sequence of
nonempty open subsets of W has a common cluster point (for Hausdorff groups this holds when the closure of an
open neighborhood of the identity is pseudocompact, in particular for all pseudocompact groups);
(3) the topology of G is given by a complete metric.
It also proves that every strong Choquet group is Choquet, so that in these classes the two properties agree.
What stays open: Choquet groups outside these classes. By the results of the paper a Choquet group that is a
σ-space, for instance metrizable, falls under (3).

Modelling: in the Choquet game player E chooses nonempty open sets U 0 ⊇ V 0 ⊇ U 1 ⊇ V 1 ⊇ ... alternating with
player O, who chooses the V n; O wins if the intersection is nonempty. In the strong Choquet game E also
chooses points x n in U n, and O must take V n with x n in V n. A strategy of O maps the finite list of
the moves of E so far to an open set. The space is (strong) Choquet if O has a winning strategy.
The parent statement was part of Theorem 1 of the paper, which does not concern this question.
Cases (1) and (3) are standard facts; we did not check whether (2) is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1901_01420_c2

open Topology Set

/-- The answer of the strategy `s` after the moves `u 0, ..., u n` of player E. -/
def answer {M X : Type} (s : List M → Set X) (u : ℕ → M) (n : ℕ) : Set X :=
  s (List.ofFn fun i : Fin (n + 1) => u i)

/-- `X` is a strong Choquet space. -/
def StrongChoquet (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s : List (Set X × X) → Set X, ∀ (U : ℕ → Set X) (x : ℕ → X),
    let V := answer s fun n => (U n, x n)
    (∀ n, (∀ k ≤ n, IsOpen (U k) ∧ x k ∈ U k) → (∀ k < n, U (k + 1) ⊆ V k) →
      IsOpen (V n) ∧ x n ∈ V n ∧ V n ⊆ U n) ∧
    ((∀ n, IsOpen (U n) ∧ x n ∈ U n ∧ U (n + 1) ⊆ V n) → (⋂ n, U n).Nonempty)

/-- `X` is a Choquet space. -/
def Choquet (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s : List (Set X) → Set X, ∀ U : ℕ → Set X,
    let V := answer s U
    (∀ n, (∀ k ≤ n, IsOpen (U k) ∧ (U k).Nonempty) → (∀ k < n, U (k + 1) ⊆ V k) →
      IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ U n) ∧
    ((∀ n, IsOpen (U n) ∧ (U n).Nonempty ∧ U (n + 1) ⊆ V n) → (⋂ n, U n).Nonempty)

/-- The identity has a neighborhood `W` such that decreasing sequences of nonempty open subsets of `W` have a
common cluster point. -/
def LocallyFeeblyCompactGroup (G : Type) [TopologicalSpace G] [Group G] : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ O : ℕ → Set G, (∀ n, IsOpen (O n) ∧ (O n).Nonempty ∧ O n ⊆ W ∧ O (n + 1) ⊆ O n) →
    (⋂ n, closure (O n)).Nonempty

theorem main :
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
      LocallyCompactSpace G ∨ LocallyFeeblyCompactGroup G ∨ TopologicalSpace.IsCompletelyMetrizableSpace G →
      StrongChoquet G ∧ Choquet G) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G], StrongChoquet G → Choquet G) := by sorry

end OMA.S_arxiv_1901_01420_c2
