-- corrects: mo-362150
import Mathlib

/-!
Euclidean volume of symmetric matrices in operator norm, https://mathoverflow.net/questions/362150
Credit: @pankajarm
Coordinates: `v : Sym2 (Fin n) → ℝ`, one real coordinate per unordered pair `{i, j}`, so
`N = C(n+1, 2) = n(n+1)/2`, and `φ(v)` is the symmetric matrix with entries `φ(v)ᵢⱼ = v{i,j}`.
`H n` is the set of `v` with `‖φ(v) x‖ ≤ ‖x‖` for all `x`, i.e. operator norm at most one.
Partial answer: for `n ≥ 1`, `(2/n)^N ≤ Vol(H_n) ≤ 2^N` (Lebesgue measure on `ℝ^N`); for `n = 1`
this gives the exact value `2`. The exact formula for `n ≥ 2` is not covered.
-/

namespace OMA.S_mo_362150_c2

open MeasureTheory

/-- The symmetric matrix with coordinates `v`. -/
def sym {n : ℕ} (v : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v s(i, j)

/-- Coordinates of the symmetric matrices of operator norm at most one. -/
def H (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {v | ∀ x : Fin n → ℝ, (sym v).mulVec x ⬝ᵥ (sym v).mulVec x ≤ x ⬝ᵥ x}

theorem main : ∀ n : ℕ, 0 < n →
    ENNReal.ofReal ((2 / n : ℝ) ^ Nat.choose (n + 1) 2) ≤ volume (H n) ∧
    volume (H n) ≤ 2 ^ Nat.choose (n + 1) 2 := by
  sorry

end OMA.S_mo_362150_c2
