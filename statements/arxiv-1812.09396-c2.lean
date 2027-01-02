-- corrects: arxiv-1812.09396
import Mathlib

/-!
# Tuple domination on circular-arc graphs: exact values on all powers of cycles

Source: https://arxiv.org/abs/1812.09396 (M. P. Dobson, V. Leoni, M. I. Lopez Pujato, December 2018)
Credit: @pankajarm

## The question

From the abstract: "The k-tuple domination is NP-hard even for chordal graphs. For the class of
circular-arc graphs, its complexity remains open for k ≥ 2." The open problem: for each fixed `k ≥ 2`,
is `k`-tuple domination on circular-arc graphs solvable in polynomial time, or NP-hard? The paper
settles a subclass (graphs whose augmented adjacency matrix has the consecutive 0's property, for
`2 ≤ k ≤ |U| + 3`).

## What is stated

This is a PARTIAL result: an exact closed formula on one natural infinite family of circular-arc
graphs, the powers of cycles `C_n^r`, for every `k`. It does not address the complexity question
for general circular-arc graphs.

`cyclePower n r` is the graph on `ZMod n` in which two distinct vertices are adjacent when their
cyclic distance is at most `r`. A `k`-tuple dominating set `D` has at least `k` of its vertices in
every closed neighbourhood `N[v]`, and `tupleNumber G k` is the least size of such a set (the usual
`γ×k`). For all `n, r, k` with `2r + 1 ≤ n`:

1. if `k ≤ 2r + 1`, then `γ×k(C_n^r) = ⌈k n / (2r + 1)⌉`, written `(k n + 2r) / (2r + 1)` in natural
   number division;
2. if `k > 2r + 1`, no `k`-tuple dominating set exists (every closed neighbourhood has exactly
   `2r + 1` vertices).

The condition `2r + 1 ≤ n` is what makes `C_n^r` have closed neighbourhoods of size `2r + 1`; for
smaller `n` the graph is complete. These graphs are proper circular-arc graphs: take for vertex `i`
the arc from `i` to `i + r` on a circle of length `n`. That remark is not part of `main` and is not
proved here.

Not covered: the complexity of `k`-tuple domination on circular-arc graphs in general, the open
question, is untouched. The formula gives a linear-time answer only on this family.

## How it is settled

Lower bound by double counting: summing `|N[v] ∩ D|` over all `v` gives `(2r + 1)|D| ≥ k n`. Upper
bound by a balanced set: with `m = ⌈k n / (2r + 1)⌉`, take `D = {i : ⌊i m / n⌋ < ⌊(i + 1) m / n⌋}`.
It has `m` elements, and any `2r + 1` cyclically consecutive vertices hold
`⌊(a + 2r + 1) m / n⌋ - ⌊a m / n⌋ ≥ k` of them. The argument is elementary and ours.

## Earlier work

- The case `r = 1`, `k = 2` (double domination of cycles, `⌈2n/3⌉`) is usually credited to Harary and Haynes
  (Double domination in graphs, Ars Combin. 55, 2000). We did not search further for the general
  formula; it is elementary and may well be known.
- The parent `statements/arxiv-1812.09396.lean` states Proposition 1 of the paper (deleting a
  universal vertex lowers `k` and `γ×k` by one), which mentions neither circular-arc graphs nor
  complexity. It was flagged in issue 186632 (Treescape69; confirmed by jswiergo and CydeWeys).
-/

open Finset

namespace OMA.S_arxiv_1812_09396_c2

/-- The `r`-th power of the cycle on `ZMod n`: two distinct vertices are adjacent when they are at
cyclic distance at most `r`. -/
def cyclePower (n r : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel fun a b => ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ b = a + j

/-- The number of vertices of `D` in the closed neighbourhood `N[v]`. -/
noncomputable def closedHits {V : Type*} (G : SimpleGraph V) (D : Finset V) (v : V) : ℕ := by
  classical
  exact (D.filter fun w => w = v ∨ G.Adj v w).card

/-- `D` is a `k`-tuple dominating set: every closed neighbourhood holds at least `k` vertices of `D`. -/
def IsTupleDominating {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ v, k ≤ closedHits G D v

/-- The `k`-tuple domination number: the least size of a `k`-tuple dominating set. -/
noncomputable def tupleNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {c | ∃ D : Finset V, IsTupleDominating G k D ∧ D.card = c}

theorem main :
    ∀ n r k : ℕ, 2 * r + 1 ≤ n →
      (k ≤ 2 * r + 1 → tupleNumber (cyclePower n r) k = (k * n + 2 * r) / (2 * r + 1)) ∧
      (2 * r + 1 < k → ∀ D : Finset (ZMod n), ¬ IsTupleDominating (cyclePower n r) k D) := by
  sorry

end OMA.S_arxiv_1812_09396_c2
