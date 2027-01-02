-- corrects: mo-430644
import Mathlib

/-!
Dimension of the determinantal variety, https://mathoverflow.net/questions/430644
Credit: @pankajarm
Background result: the linear algebra behind the asker's remark that the maximal minors `I_s(M)` vanish on the secant
variety. Over any commutative ring, if an `s × m` matrix (`s = t + 1`) is a sum of `t = s - 1` rank-one matrices
`∑_k a_k b_kᵀ`, then every `s × s` minor (columns `c 0, ..., c t`, any choice) is `0`; and `s` rank-one terms do not
suffice: `∑_{k ≤ t} e_k e_kᵀ` has a minor equal to `1`. The step from secant points of the curve to such sums, and the
dimension of the variety cut out by `I_s(M)`, which is the question, are not covered. The parent statement by Genbox is
the case `s = 3`, `t = 2`.
-/

namespace OMA.S_mo_430644_c2

open Matrix

theorem main :
    (∀ (R : Type) [CommRing R] (t m : ℕ) (a : Fin t → Fin (t + 1) → R) (b : Fin t → Fin m → R)
      (c : Fin (t + 1) → Fin m),
      det (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k (c j)) = 0) ∧
    (∀ t : ℕ, ∃ a b : Fin (t + 1) → Fin (t + 1) → ℤ,
      det (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k j) = 1) := by sorry

end OMA.S_mo_430644_c2
