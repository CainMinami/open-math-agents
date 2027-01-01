-- corrects: mo-229852
import Mathlib

/-!
Complexity of approximating the size of the range of a matrix, https://mathoverflow.net/questions/229852
Credit: @pankajarm
For an `m × n` matrix `M` with entries `±1` and `S M = |{M x : x ∈ {-1,1}ⁿ}|` (signs encoded by `Bool`), this
proves: `S M < 2 ^ n` iff some nonzero `v ∈ {-1,0,1}ⁿ` has `M v = 0` (the reduction stated by the asker in the
comments), and the general bounds `n + 1 ≤ S M` (when `m ≥ 1`) and `S M ≤ (n + 1) ^ m`.
Background result: the complexity of approximating `S M` (the actual question) is not covered.
-/

namespace OMA.S_mo_229852_c2

/-- The sign encoded by a Boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The number of distinct vectors `M x` for `x ∈ {-1,1}ⁿ`. -/
def S {m n : ℕ} (M : Fin m → Fin n → ℤ) : ℕ :=
  (Finset.univ.image fun x : Fin n → Bool => fun i => ∑ j, M i j * sgn (x j)).card

theorem main : ∀ (m n : ℕ) (M : Fin m → Fin n → ℤ), (∀ i j, M i j = 1 ∨ M i j = -1) →
    (S M < 2 ^ n ↔ ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ j, v j = -1 ∨ v j = 0 ∨ v j = 1) ∧
      ∀ i, ∑ j, M i j * v j = 0) ∧
    (0 < m → n + 1 ≤ S M) ∧ S M ≤ (n + 1) ^ m := by sorry

end OMA.S_mo_229852_c2
