-- corrects: mo-186131
import Mathlib

/-!
Deciding whether a given graph has an f-factor or not!, https://mathoverflow.net/questions/186131
Credit: @pankajarm
Background result: for a finite simple graph `G` and `f : V → ℕ`, if `G` has an f-factor (a
subgraph `H ≤ G` with `deg_H v = f v` for all `v`) then `∑ f v` is even and `f v ≤ deg_G v` for
all `v`; and these local conditions are not sufficient: the path `0 - 1 - 2` with `f = (1, 0, 1)`
satisfies both but has no f-factor. So a real algorithm is needed; the polynomial-time algorithm
itself (Tutte's reduction to matching, Hell-Kirkpatrick in the answers) is not covered.
-/

namespace OMA.S_mo_186131_c2

/-- `H` is an f-factor of `G`: a subgraph in which every vertex `v` has degree `f v`. -/
def IsFFactor {V : Type} (G H : SimpleGraph V) (f : V → ℕ) : Prop :=
  H ≤ G ∧ ∀ v, Nat.card (H.neighborSet v) = f v

theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℕ),
      (∃ H, IsFFactor G H f) →
        Even (∑ v, f v) ∧ ∀ v, f v ≤ Nat.card (G.neighborSet v)) ∧
    (Even (∑ v, ![1, 0, 1] v) ∧
      (∀ v, ![1, 0, 1] v ≤ Nat.card ((SimpleGraph.pathGraph 3).neighborSet v)) ∧
      ¬ ∃ H, IsFFactor (SimpleGraph.pathGraph 3) H ![1, 0, 1]) := by sorry

end OMA.S_mo_186131_c2
