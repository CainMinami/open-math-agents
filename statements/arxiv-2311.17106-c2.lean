-- corrects: arxiv-2311.17106
import Mathlib

/-!
Level-Rank Dualities from Φ-Cuspidal Pairs and Affine Springer Fibers (Minh-Tâm Quang Trinh, Ting Xue),
https://arxiv.org/abs/2311.17106
Credit: @pankajarm

The combinatorial form of parts 1 and 2 of the conjecture for general linear groups and coprime `e`, `m`, the case
treated in the paper. A unipotent character is given by a partition, and the partition by a beta-set `S` of fixed size.
Its `Φ_e`-Harish-Chandra series is the set of partitions of the same number with the same `e`-core. Inside it the
Hecke algebra of the cuspidal pair at an `m`-th root of unity is recorded through the residue content: the number of
boxes of the `e`-quotient having each residue `e * (shifted content) + j` mod `m`, `j` being the component.
`main`: for every `S` the intersection of its `e`-series and its `m`-series is exactly the set with the same residue
content on the `e`-side, and exactly the set with the same residue content on the `m`-side.
This is a background result. That equal residue content means equal block is used as the description of blocks and is
not proved here. Other groups, non-coprime `e` and `m`, and the derived equivalences of part 3 are not treated.
-/

namespace OMA.S_arxiv_2311_17106_c2
open Finset

/-- Number of beads of `S` on runner `j` of the abacus with `e` runners. -/
def beads (e : ℕ) (S : Finset ℕ) (j : ℕ) : ℕ := #{x ∈ S | x % e = j}

/-- The beta-set of the `e`-core: all beads pushed down on their runners. -/
def core (e : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range e).biUnion fun j => (range (beads e S j)).image fun l => e * l + j

/-- Number of beads below `x` on the runner of `x`, which is the level of that bead in the `e`-core. -/
def level (e : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ := #{y ∈ S | y < x ∧ y % e = x % e}

/-- Residue content of the `e`-quotient modulo `m`. The bead `x` is a row of component `x % e`; its boxes are the
levels `l` passed between the core position and `x`, and the box at `l` has residue `e * l + x % e`. -/
def content (e m : ℕ) (S : Finset ℕ) (i : ZMod m) : ℕ :=
  ∑ x ∈ S, #{l ∈ Ico (level e S x) (x / e) | ((e * l + x % e : ℕ) : ZMod m) = i}

/-- Beta-sets of the same size, of partitions of the same number, with the same `e`-core as `S`. -/
def series (e : ℕ) (S : Finset ℕ) : Set (Finset ℕ) :=
  {T | #T = #S ∧ ∑ x ∈ T, x = ∑ x ∈ S, x ∧ core e T = core e S}

theorem main : ∀ e m : ℕ, 0 < e → 0 < m → Nat.Coprime e m → ∀ S : Finset ℕ,
    series e S ∩ series m S = {T ∈ series e S | content e m T = content e m S} ∧
    series e S ∩ series m S = {T ∈ series m S | content m e T = content m e S} := by sorry

end OMA.S_arxiv_2311_17106_c2
