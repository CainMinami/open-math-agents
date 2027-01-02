-- corrects: mo-414412
import Mathlib

/-!
Do the polyhedral homologies of a polyhedron coincide with the polyhedral homologies of its subdivision?
https://mathoverflow.net/questions/414412
Credit: @pankajarm
The comments reduce the question (via acyclic models, John Wiltshire-Gordon's suggestion) to: the augmented
polyhedral chain complex of a single polytope is acyclic. This proves that for a polygon with `N = n + 1` vertices
(`N ≥ 3` is a polygon; the algebra holds for all `N`): `0 → ℤ → ℤᴺ → ℤᴺ → ℤ → 0`, with the face mapped to the sum
of its edges, edge `i` to `vᵢ₊₁ - vᵢ` and the augmentation the sum, is exact. This is a partial answer: polytopes
of dimension `≥ 3` and the subdivision invariance itself are not covered.
-/

namespace OMA.S_mo_414412_c2

/-- `∂₁`: the coefficient at vertex `v` is (edge `v - 1` ends at `v`) minus (edge `v` starts at `v`). -/
def d1 {n : ℕ} (c : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun v => c (v - 1) - c v

/-- `∂₂`: the face goes to the sum of all edges. -/
def d2 {n : ℕ} (k : ℤ) : Fin (n + 1) → ℤ := fun _ => k

/-- The augmentation. -/
def eps {n : ℕ} (c : Fin (n + 1) → ℤ) : ℤ := ∑ v, c v

theorem main : ∀ n : ℕ,
    (∀ k : ℤ, d1 (d2 (n := n) k) = 0) ∧ (∀ c : Fin (n + 1) → ℤ, eps (d1 c) = 0) ∧
    Function.Injective (d2 (n := n)) ∧ Function.Surjective (eps (n := n)) ∧
    (∀ c : Fin (n + 1) → ℤ, d1 c = 0 → ∃ k, c = d2 k) ∧
    (∀ e : Fin (n + 1) → ℤ, eps e = 0 → ∃ c, d1 c = e) := by sorry

end OMA.S_mo_414412_c2
