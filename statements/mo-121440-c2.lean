-- corrects: mo-121440
import Mathlib

/-!
The operations ⊠ and ⊞ on the Galois side, https://mathoverflow.net/questions/121440
Credit: @pankajarm
Background result. Under local Langlands, `π₁ ⊠ π₂` and `π₁ ⊞ π₂` correspond to the tensor product and
direct sum of Weil–Deligne representations `(r, N)`, with `r(w) N = q(w) • N r(w)`, `N` nilpotent.
In matrix form, for one element `w` with `q = q(w)`: the Kronecker pair `(A₁ ⊗ A₂, N₁ ⊗ 1 + 1 ⊗ N₂)`
again has nilpotent monodromy, satisfies the same relation, and has trace `tr A₁ · tr A₂`; the
block-diagonal pair has nilpotent monodromy, satisfies the relation and has trace `tr A₁ + tr A₂`. So,
element by element, both operations preserve the Weil–Deligne conditions (the operations come from
Langlands' paper cited in the comments); the automorphic side is not covered.
-/

namespace OMA.S_mo_121440_c2

open Matrix
open scoped Kronecker

theorem main : ∀ (n m : ℕ) (A₁ N₁ : Matrix (Fin n) (Fin n) ℂ) (A₂ N₂ : Matrix (Fin m) (Fin m) ℂ)
    (q : ℂ), IsNilpotent N₁ → IsNilpotent N₂ →
    A₁ * N₁ = q • (N₁ * A₁) → A₂ * N₂ = q • (N₂ * A₂) →
    (IsNilpotent (N₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N₂) ∧
      (A₁ ⊗ₖ A₂) * (N₁ ⊗ₖ 1 + 1 ⊗ₖ N₂) = q • ((N₁ ⊗ₖ 1 + 1 ⊗ₖ N₂) * (A₁ ⊗ₖ A₂)) ∧
      trace (A₁ ⊗ₖ A₂) = trace A₁ * trace A₂) ∧
    (IsNilpotent (fromBlocks N₁ 0 0 N₂) ∧
      fromBlocks A₁ 0 0 A₂ * fromBlocks N₁ 0 0 N₂ = q • (fromBlocks N₁ 0 0 N₂ * fromBlocks A₁ 0 0 A₂) ∧
      trace (fromBlocks A₁ 0 0 A₂) = trace A₁ + trace A₂) := by sorry

end OMA.S_mo_121440_c2
