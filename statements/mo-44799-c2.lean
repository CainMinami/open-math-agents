-- corrects: mo-44799
import Mathlib

/-!
Standard polynomials applied to matrices (bis), https://mathoverflow.net/questions/44799
Credit: @pankajarm
Partial answer: the case of `2 × 2` matrices over an arbitrary field `k`, for all even `r = 2p` with `p ≥ 1`.
The image of `S_2` is exactly the set of matrices of trace zero, and the image of `S_{2p}` is `{0}` for every `p ≥ 2`.
So for `n = 2` every image is given by polynomial equations, and the image for `p + 1` is contained in the image for `p`.
Matrices of size `n ≥ 3` are left open here.
-/

namespace OMA.S_mo_44799_c2

/-- The standard polynomial `S_r` evaluated at `x 0, ..., x (r-1)` in a ring. -/
def stdPoly {R : Type} [Ring R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn fun i => x (σ i)).prod

/-- The image of `S_{2p}` on `n × n` matrices over `k`. -/
def image (k : Type) [Field k] (n p : ℕ) : Set (Matrix (Fin n) (Fin n) k) :=
  Set.range fun x : Fin (2 * p) → Matrix (Fin n) (Fin n) k => stdPoly x

theorem main : ∀ (k : Type) [Field k],
    image k 2 1 = {M | M.trace = 0} ∧
    (∀ p : ℕ, 2 ≤ p → image k 2 p = {0}) ∧
    (∀ p : ℕ, 1 ≤ p → image k 2 (p + 1) ⊆ image k 2 p) := by sorry

end OMA.S_mo_44799_c2
