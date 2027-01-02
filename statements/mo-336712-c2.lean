-- corrects: mo-336712
import Mathlib

/-!
cohomology of nilpotent matrices of fixed m-th power, https://mathoverflow.net/questions/336712
Credit: @pankajarm
This is a partial answer: the fibers of `A ↦ A^2` over the nilpotent of Jordan type `(2, …, 2)` (`n = 2k`, `m = 2`),
for every `k`. With `kⁿ = kᵏ ⊕ kᵏ` and `B = [[0, 1], [0, 0]]` in block form (`B e₂ᵢ = e₁ᵢ`), `main` proves, over
any commutative ring: `A^2 = B` iff `A = [[p, q], [0, p]]` with `p^2 = 0` and `p q + q p = 1`; every such `A`
satisfies `A^4 = 0` (so lies in `N`); and for `k = 2` the fiber is nonempty (`p = E₁₂`, `q = E₂₁`).
Other Jordan types of `B`, and the dimension, components, singularities and cohomology of these fibers, are not covered.
-/

namespace OMA.S_mo_336712_c2

/-- The nilpotent `B = [[0, 1], [0, 0]]` of Jordan type `(2, …, 2)`, in block form. -/
def B (R : Type) [CommRing R] (k : Type) [Fintype k] [DecidableEq k] : Matrix (k ⊕ k) (k ⊕ k) R :=
  Matrix.fromBlocks 0 1 0 0

/-- An explicit square root of `B` for `k = 2`. -/
def rootEx (R : Type) [CommRing R] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks !![0, 1; 0, 0] !![0, 0; 1, 0] 0 !![0, 1; 0, 0]

theorem main :
    (∀ (R : Type) [CommRing R] (k : Type) [Fintype k] [DecidableEq k] (A : Matrix (k ⊕ k) (k ⊕ k) R),
      (A ^ 2 = B R k ↔ ∃ p q : Matrix k k R,
        A = Matrix.fromBlocks p q 0 p ∧ p * p = 0 ∧ p * q + q * p = 1) ∧
      (A ^ 2 = B R k → A ^ 4 = 0)) ∧
    (∀ (R : Type) [CommRing R], rootEx R ^ 2 = B R (Fin 2)) := by
  sorry

end OMA.S_mo_336712_c2
