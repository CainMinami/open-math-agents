-- corrects: mo-362150-c2
import Mathlib

/-!
Euclidean volume of symmetric matrices in operator norm.
Original source: https://mathoverflow.net/questions/362150

Coordinates: `v : Sym2 (Fin n) → ℝ` gives one real coordinate per unordered pair `{i, j}`,
so `Sym2 (Fin n)` has cardinality `C(n + 1, 2) = n(n + 1)/2`, and `sym v` is the real
symmetric `n × n` matrix with entries `(sym v) i j = v s(i, j)`.
`H n` is the unit ball of real symmetric `n × n` matrices in the `ℓ₂ → ℓ₂` operator norm,
i.e., those `v` satisfying `‖(sym v) x‖₂ ≤ ‖x‖₂` for all `x : Fin n → ℝ`.

The definitions `sym` and `H` are reused from `mo-362150-c2`.
The statement `mo-362150-c2` only gave upper and lower bounds `(2 / n)^N ≤ Vol(H_n) ≤ 2^N`
rather than a formula for `Vol(H_n)`. This edition states the exact closed-form formula
for the Lebesgue volume `volume (H n)` for every `n : ℕ`:
  `Vol(H_n) = 2^(C(n + 1, 2)) * π^(n(n - 1)/4) * ∏_{k=1}^n Γ((k + 1)/2)^2 / Γ((n + k + 2)/2)`.
-/

namespace OMA.S_mo_362150_c3

open MeasureTheory

/-- The symmetric matrix with coordinates `v`. -/
def sym {n : ℕ} (v : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v s(i, j)

/-- Coordinates of the symmetric matrices of operator norm at most one. -/
def H (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {v | ∀ x : Fin n → ℝ, (sym v).mulVec x ⬝ᵥ (sym v).mulVec x ≤ x ⬝ᵥ x}

/-- Exact Euclidean volume of the operator-norm unit ball `H n` of real symmetric
`n × n` matrices in upper-triangular entry coordinates. -/
theorem main : ∀ n : ℕ,
    volume (H n) =
      ENNReal.ofReal
        ((2 : ℝ) ^ Nat.choose (n + 1) 2 *
          Real.pi ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) *
          ∏ k ∈ Finset.Icc 1 n,
            Real.Gamma (((k : ℝ) + 1) / 2) ^ 2 /
              Real.Gamma (((n : ℝ) + (k : ℝ) + 2) / 2)) := by
  sorry

end OMA.S_mo_362150_c3
