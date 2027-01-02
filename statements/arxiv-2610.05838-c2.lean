-- corrects: arxiv-2610.05838
import Mathlib

/-!
Resolving Two Open Problems of Planar B_k-CPG Recognition: k = 0, 1 (Bin Sun, Shou-Jun Xu, Yu Yang),
https://arxiv.org/abs/2610.05838
Credit: @pankajarm
The open point is the complexity of the remaining planar `B_k`-CPG recognition problem. This is a partial answer, on the
upper bound side only, for every `k` and every finite graph, planar or not. A `B_k`-CPG graph with `n` vertices has a
representation whose corners all have natural number coordinates below `n (k + 2)`. So for fixed `k` a polynomial size
certificate exists, and recognition is a finite search over a grid of polynomial size. Moreover allowing corners at
arbitrary real points instead of grid points gives no new graphs. The proof moves the lines of the grid by an
increasing continuous map in each coordinate. NP-hardness of the remaining case is not proved here and stays open.
-/

namespace OMA.S_arxiv_2610_05838_c2

/-- The `i`-th segment of the polyline with corners `c 0, ..., c m`. -/
def seg {m : ℕ} (c : Fin (m + 1) → ℝ × ℝ) (i : Fin m) : Set (ℝ × ℝ) :=
  segment ℝ (c i.castSucc) (c i.succ)

/-- All points of the polyline. -/
def pts {m : ℕ} (c : Fin (m + 1) → ℝ × ℝ) : Set (ℝ × ℝ) := ⋃ i, seg c i

/-- The interior of the polyline, that is, all its points except its two ends. -/
def inside {m : ℕ} (c : Fin (m + 1) → ℝ × ℝ) : Set (ℝ × ℝ) := pts c \ {c 0, c (Fin.last m)}

/-- A path with at most `k` bends: between `1` and `k + 1` proper axis-parallel segments, where two segments meet only
if they are consecutive, and then only in their common corner. -/
def IsBendPath (k : ℕ) {m : ℕ} (c : Fin (m + 1) → ℝ × ℝ) : Prop :=
  0 < m ∧ m ≤ k + 1 ∧
  (∀ i : Fin m, c i.castSucc ≠ c i.succ) ∧
  (∀ i : Fin m, (c i.castSucc).1 = (c i.succ).1 ∨ (c i.castSucc).2 = (c i.succ).2) ∧
  (∀ i j : Fin m, i < j → ∀ p ∈ seg c i ∩ seg c j, j.val = i.val + 1 ∧ p = c j.castSucc)

/-- The paths `c v` have at most `k` bends, are pairwise interiorly disjoint, and two different vertices are adjacent
exactly when their paths touch. -/
def IsRep (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (m : Fin n → ℕ)
    (c : (v : Fin n) → Fin (m v + 1) → ℝ × ℝ) : Prop :=
  (∀ v, IsBendPath k (c v)) ∧
  (∀ u v, u ≠ v → Disjoint (inside (c u)) (inside (c v))) ∧
  (∀ u v, u ≠ v → (G.Adj u v ↔ (pts (c u) ∩ pts (c v)).Nonempty))

/-- `G` is `B_k`-CPG: it has such a representation with all corners on the grid `ℤ × ℤ`. -/
def IsCPG (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m c, IsRep k G m c ∧ ∀ v i, ∃ x y : ℤ, c v i = ((x : ℝ), (y : ℝ))

theorem main :
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)),
      (IsCPG k G ↔ ∃ m c, IsRep k G m c ∧
        ∀ v i, ∃ x y : ℕ, x < n * (k + 2) ∧ y < n * (k + 2) ∧ c v i = ((x : ℝ), (y : ℝ))) ∧
      (IsCPG k G ↔ ∃ m c, IsRep k G m c) := by sorry

end OMA.S_arxiv_2610_05838_c2
