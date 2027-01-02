-- corrects: arxiv-2007.06325-c2
import Mathlib

/-!
Approximate Vertex Enumeration, https://arxiv.org/abs/2007.06325

Open question in the source (abstract and Section 7, Question 1):
"It remains open whether or not the approximate double description method (without any
restricting condition) is correct for polytopes of dimension 4 and higher."

What was missing in `arxiv-2007.06325-c2`:
`arxiv-2007.06325-c2` only proved correctness (1) after a single cut (`n = d + 2`) and
(2) under an extra per-step assumption `SkipsHarmless` on pairs skipped by the edge test
`|I(u) ∩ I(w)| ≥ d - 1`. It did not settle unrestricted correctness of Algorithm 2 for
arbitrary numbers of cuts in dimensions `d ≥ 4`.

This statement (`arxiv-2007.06325-c3`) states the full unrestricted correctness of Algorithm 2
(the approximate double description method) in every dimension `d ≥ 1` (in particular, all
`d ≥ 4`), for every tolerance `ε ≥ 0`, every number of inequalities `n ≥ d + 1`, and every
valid choice of partitions and intersection points allowed by the algorithm.

Modelling (extending `arxiv-2007.06325-c2` to track distinct graph vertex identifiers as in
Algorithm 2):
- `Poly A n t` is `{x ∈ ℝ^d | ∀ i < n, A i · x ≤ t}`. For `ε ≥ 0`, `Poly A n (1 + ε)` equals
  the dilated polytope `(1 + ε) P` where `P = Poly A n 1`.
- `State d` stores a finite set `V` of vertex identifiers together with the coordinate function
  `coord : ℕ → Fin d → ℝ` and the incidence-set function `idx : ℕ → Finset ℕ`.
- `Init A ε s` initializes `s` with the `d + 1` vertices `u j` of `(1 + ε/2) S` where
  `S = Poly A (d + 1) 1` is a `d`-simplex and `idx j = {0, ..., d} \ {j}` (lines 2-3 of
  Algorithm 2 and line 3 of Algorithm 4).
- `Step A ε i s s'` performs one outer iteration (lines 4-15 of Algorithm 2) for the `i`-th
  inequality `A i · x ≤ 1`, partitioning `s.V` into disjoint `Vm` (nonempty), `V0`, `Vp`,
  adding a node `newId u w` on the segment `[coord u, coord w]` for every `(u, w) ∈ Vm × Vp`
  with `|idx u ∩ idx w| ≥ d - 1`, inserting `i` into the index sets of `V0` and all new nodes,
  and discarding `Vp`.
- `Run A ε n s` holds if `s` is reachable from an initial state after processing the first `n`
  inequalities without any restricting conditions.
- `Correct A ε n s` states `P ⊆ conv(coord(V)) ⊆ (1 + ε) P`.
-/

namespace OMA.S_arxiv_2007_06325_c3

/-- State of Algorithm 2: finite set of vertex identifiers `V`, coordinate map `coord`, and
incidence-index map `idx`. -/
structure State (d : ℕ) where
  V : Finset ℕ
  coord : ℕ → Fin d → ℝ
  idx : ℕ → Finset ℕ

/-- Points satisfying the first `n` inequalities with right-hand side `t`. -/
def Poly {d : ℕ} (A : ℕ → Fin d → ℝ) (n : ℕ) (t : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i < n, A i ⬝ᵥ x ≤ t}

/-- Lines 2-3 of Algorithm 2 (with incidence sets as in Algorithm 4): `s` holds the `d + 1`
vertices `u j` of the simplex `(1 + ε/2) S`, where `u j` lies on all facets except the `j`-th. -/
def Init {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (s : State d) : Prop :=
  ∃ u : Fin (d + 1) → Fin d → ℝ,
    AffineIndependent ℝ u ∧
    Poly A (d + 1) (1 + ε / 2) = convexHull ℝ (Set.range u) ∧
    (∀ (j : Fin (d + 1)) (i : ℕ), i < d + 1 → i ≠ j → A i ⬝ᵥ u j = 1 + ε / 2) ∧
    s.V = Finset.range (d + 1) ∧
    (∀ j : Fin (d + 1), s.coord j = u j ∧ s.idx j = (Finset.range (d + 1)).erase j)

/-- Lines 4-15 of Algorithm 2: one iteration adding inequality `A i · x ≤ 1`.
`Vm`, `V0`, `Vp` partition `s.V`, and `newId u w` assigns a node identifier to each
crossing edge `(u, w) ∈ Vm × Vp` with `|idx u ∩ idx w| ≥ d - 1`. -/
def Step {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (i : ℕ) (s s' : State d) : Prop :=
  ∃ (Vm V0 Vp : Finset ℕ) (newId : ℕ → ℕ → ℕ),
    Vm ∪ V0 ∪ Vp = s.V ∧ Disjoint Vm V0 ∧ Disjoint Vm Vp ∧ Disjoint V0 Vp ∧
    Vm.Nonempty ∧
    (∀ v ∈ Vm, A i ⬝ᵥ s.coord v < 1 + ε / 2) ∧
    (∀ v ∈ Vp, 1 + ε / 2 < A i ⬝ᵥ s.coord v) ∧
    (∀ v ∈ V0, 1 ≤ A i ⬝ᵥ s.coord v ∧ A i ⬝ᵥ s.coord v ≤ 1 + ε) ∧
    (∀ u ∈ Vm, s'.coord u = s.coord u ∧ s'.idx u = s.idx u) ∧
    (∀ v ∈ V0, s'.coord v = s.coord v ∧ s'.idx v = insert i (s.idx v)) ∧
    (∀ u ∈ Vm, ∀ w ∈ Vp, d - 1 ≤ (s.idx u ∩ s.idx w).card →
      s'.coord (newId u w) ∈ segment ℝ (s.coord u) (s.coord w) ∧
      1 ≤ A i ⬝ᵥ s'.coord (newId u w) ∧ A i ⬝ᵥ s'.coord (newId u w) ≤ 1 + ε ∧
      s'.idx (newId u w) = insert i (s.idx u ∩ s.idx w)) ∧
    (∀ v, v ∈ s'.V ↔ v ∈ Vm ∨ v ∈ V0 ∨
      ∃ u ∈ Vm, ∃ w ∈ Vp, d - 1 ≤ (s.idx u ∩ s.idx w).card ∧ v = newId u w)

/-- `s` is a possible state of Algorithm 2 after processing the first `n` inequalities without
any restricting conditions. -/
inductive Run {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) : ℕ → State d → Prop
  | init (s : State d) : Init A ε s → Run A ε (d + 1) s
  | step (n : ℕ) (s s' : State d) : Run A ε n s → Step A ε n s s' → Run A ε (n + 1) s'

/-- `s` yields an `ε`-approximate V-representation of `Poly A n 1`. -/
def Correct {d : ℕ} (A : ℕ → Fin d → ℝ) (ε : ℝ) (n : ℕ) (s : State d) : Prop :=
  Poly A n 1 ⊆ convexHull ℝ (s.coord '' (s.V : Set ℕ)) ∧
  convexHull ℝ (s.coord '' (s.V : Set ℕ)) ⊆ Poly A n (1 + ε)

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (A : ℕ → Fin d → ℝ) (ε : ℝ), 0 ≤ ε →
      ∀ (n : ℕ) (s : State d), Run A ε n s → Correct A ε n s := by sorry

end OMA.S_arxiv_2007_06325_c3
