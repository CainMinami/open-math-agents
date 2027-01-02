-- corrects: mo-226341-c2
import Mathlib

/-!
# Exact pebble-separation number for graphs of bounded tree-width

Source: https://mathoverflow.net/questions/226341 (A separation property of graphs of bounded
tree-width).

`mo-226341-c2` only formalized the known path special case of Alon's tree separation lemma.
The source question asks to determine the exact minimum integer `f(k, m)` such that whenever at
most `r * m` pebbles (`r ≥ 1`) are placed on the vertices of a finite graph `G` of tree-width
at most `k`, there exists a vertex subset `X` of size at most `f(k, m)` such that every
connected component of `G - X` carries at most `r` pebbles; in particular, it asks whether the
known bound `(k + 1) * (m - 1)` can be improved so as to specialize to the tree bound `m - 1`
at `k = 1`.

`mo-226341-c3` states the complete answer for all `k : ℕ` and `m ≥ 1`:
- `f(k, m) = m - 1` for `k ≤ 1` (edgeless graphs and forests), and
- `f(k, m) = (k + 1) * (m - 1)` for `k ≥ 2`,
showing that the bound `(k + 1) * (m - 1)` is sharp for every `k ≥ 2` and `m ≥ 1`, while `k = 1`
improves to `m - 1`. The theorem asserts `IsLeast` for the set of valid bounds, combining both
the general upper bound and matching extremal lower bounds. The tree-width formulation follows
`mo-226341` (with finite bags `Finset V` of cardinality at most `k + 1`).
-/

namespace OMA.S_mo_226341_c3

/-- `G` has a tree decomposition of width at most `k`: a tree on `ι` with finite bags of size at
most `k + 1`, covering all vertices and edges, such that the nodes whose bags contain any given
vertex form a connected subtree (every tree path between two such nodes stays inside them). -/
def HasTreeWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧
    (∀ v, ∃ t, v ∈ B t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v s t, v ∈ B s → v ∈ B t → ∀ w : T.Walk s t, w.IsPath → ∀ x ∈ w.support, v ∈ B x) ∧
    (∀ t, (B t).card ≤ k + 1)

/-- Total number of pebbles in the connected component of `v` in `G - X`. -/
noncomputable def compPebbles {V : Type} (G : SimpleGraph V) (p : V → ℕ)
    (X : Finset V) (v : V) (hv : v ∉ X) : ℕ :=
  ∑ᶠ w ∈ {w : {x : V // x ∉ X} |
    (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ w}, p w.1

/-- `b` is a valid pebble-separation bound for graphs of tree-width at most `k` and parameter
`m`: for every finite graph `G` of tree-width at most `k`, every positive integer `r`, and
every pebble assignment `p : V → ℕ` with total at most `r * m`, there exists `X : Finset V`
with `X.card ≤ b` such that every connected component of `G - X` carries at most `r` pebbles. -/
def IsSepBound (k m b : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HasTreeWidthLE G k →
    ∀ (r : ℕ), 1 ≤ r → ∀ (p : V → ℕ), (∑ v, p v) ≤ r * m →
    ∃ X : Finset V, X.card ≤ b ∧
      ∀ (v : V) (hv : v ∉ X), compPebbles G p X v hv ≤ r

/-- Exact value of `f(k, m)` for `m ≥ 1`: `m - 1` when `k ≤ 1`, and `(k + 1) * (m - 1)` when
`k ≥ 2`. -/
def exactF (k m : ℕ) : ℕ :=
  if k ≤ 1 then m - 1 else (k + 1) * (m - 1)

/-- For all `k : ℕ` and `m ≥ 1`, `exactF k m` is the minimum valid pebble-separation bound
`f(k, m)`. -/
theorem main : ∀ (k m : ℕ), 1 ≤ m → IsLeast {b : ℕ | IsSepBound k m b} (exactF k m) := by
  sorry

end OMA.S_mo_226341_c3
