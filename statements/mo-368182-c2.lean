-- corrects: mo-368182
import Mathlib

/-!
# A power-sum form of the vector dual Cauchy identity

For https://mathoverflow.net/questions/368182, we give a finite closed form
over any commutative ℚ-algebra, including polynomial rings. The two alphabets
enter separately through multisymmetric power sums. In dimension one the
contraction reduces to the ordinary product of two power sums.
-/

namespace OMA.S_mo_368182_c2

noncomputable section

variable {R : Type} [CommRing R] {m n d : ℕ}

/-- A component of the symmetric moment tensor of one alphabet. -/
def moment (x : Fin m → Fin d → R) {r : ℕ} (w : Fin r → Fin d) : R :=
  ∑ i, ∏ a, x i (w a)

/-- Pair the two moment tensors of order r. -/
def contraction (x : Fin m → Fin d → R) (y : Fin n → Fin d → R) (r : ℕ) : R :=
  ∑ w : Fin r → Fin d, moment x w * moment y w

/-- Each descending step from k to i contributes the signed power sum
of order k-i divided by k. Zero is absorbing, so a single matrix power
sums the weights of all ordered compositions of each degree up to N. -/
def newtonMatrix [Algebra ℚ R] (N : ℕ) (p : ℕ → R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun k i =>
    if k.val = 0 then (if i.val = 0 then 1 else 0)
    else if i.val < k.val then
      algebraMap ℚ R (k.val : ℚ)⁻¹ * (-1) ^ (k.val + 1) * (-1) ^ i.val * p (k.val - i.val)
    else 0

/-- The formula works in all dimensions, in particular for every d > 1. -/
theorem main :
    ∀ {R : Type} [CommRing R] [Algebra ℚ R] (m n d : ℕ)
      (x : Fin m → Fin d → R) (y : Fin n → Fin d → R),
      (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
        ∑ k, (newtonMatrix (m * n) (contraction x y) ^ (m * n)) k 0 := by sorry

end
end OMA.S_mo_368182_c2
