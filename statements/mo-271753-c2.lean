-- corrects: mo-271753
import Mathlib

/-!
Is there a Handle Approximation theorem?, https://mathoverflow.net/questions/271753
Credit: @pankajarm
This is a partial answer: `main` settles the index `0` step `f'(M_0) ⊆ N_0` of the asker's first question, in every
dimension. `M` is a Hausdorff space with finitely many 0-handles, modelled as closed unit balls inside pairwise disjoint
open charts `ℝⁿ → M` (a collared 0-handle). A continuous `f : M → N` is homotopic to a map that sends all 0-handles into a
given `N_0 ⊆ N` iff for each 0-handle the image of its centre can be joined to `N_0` by a path, and the new map can be
taken equal to `f` outside the balls of radius 2. The condition always holds when every path component of `N` contains a
0-handle. Handles of index at least 1, where the comment of Daniele Zuddas suggests cellular approximation, are not
covered.
-/

namespace OMA.S_mo_271753_c2

/-- Finitely many pairwise disjoint 0-handles in `M`, each with a collar: open charts with disjoint images. -/
structure ZeroHandles (n : ℕ) (M : Type) [TopologicalSpace M] where
  count : ℕ
  chart : Fin count → EuclideanSpace ℝ (Fin n) → M
  isOpenEmbedding : ∀ j, Topology.IsOpenEmbedding (chart j)
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chart i)) (Set.range (chart j))

/-- The union of the 0-handles: the images of the closed unit balls. -/
def ZeroHandles.stage0 {n : ℕ} {M : Type} [TopologicalSpace M] (D : ZeroHandles n M) : Set M :=
  ⋃ j, D.chart j '' Metric.closedBall 0 1

/-- The union of the larger open balls of radius 2. -/
def ZeroHandles.nbhd {n : ℕ} {M : Type} [TopologicalSpace M] (D : ZeroHandles n M) : Set M :=
  ⋃ j, D.chart j '' Metric.ball 0 2

theorem main : ∀ (n : ℕ) (M N : Type) [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    (D : ZeroHandles n M) (N₀ : Set N) (f : C(M, N)),
    ((∃ g : C(M, N), f.Homotopic g ∧ Set.MapsTo g D.stage0 N₀) ↔
      ∀ j, ∃ y ∈ N₀, Joined (f (D.chart j 0)) y) ∧
    ((∀ j, ∃ y ∈ N₀, Joined (f (D.chart j 0)) y) →
      ∃ g : C(M, N), f.Homotopic g ∧ Set.MapsTo g D.stage0 N₀ ∧ ∀ x ∉ D.nbhd, g x = f x) := by sorry

end OMA.S_mo_271753_c2
