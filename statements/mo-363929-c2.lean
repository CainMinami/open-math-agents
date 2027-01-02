-- corrects: mo-363929
import Mathlib

/-!
Integral points on elliptic curve and the Lee norm, https://mathoverflow.net/questions/363929
Credit: @pankajarm
Partial answer, correcting the claim in the question's edit. For y^2 = x^3 + a x + b with a, b integers and primes
p₁ < p₂, an integral point (x, y) with 2|x| < p₁ and 2|y| < p₁ gives the pair (|x|, |y|) in both S_{p₁} and
S_{p₂}. Hence if S_{p₁} and S_{p₂} are disjoint, every integral point has p₁ ≤ 2|x| or p₁ ≤ 2|y|; the edit's
conclusion 2|x| > p₁ omits the bound on y. Whether this gives a practical test for integral points is not covered.
-/

namespace OMA.S_mo_363929_c2

/-- The Lee norm of a residue modulo `p`: `min (r mod p) (p - r mod p)`. -/
def leeNorm {p : ℕ} (r : ZMod p) : ℕ :=
  min r.val (p - r.val)

/-- `S_p`: the Lee norms of the coordinates of the affine points of `y^2 = x^3 + a x + b` over `ZMod p`. -/
def S (a b : ℤ) (p : ℕ) : Set (ℕ × ℕ) :=
  {v | ∃ x y : ZMod p, y ^ 2 = x ^ 3 + (a : ZMod p) * x + (b : ZMod p) ∧ v = (leeNorm x, leeNorm y)}

theorem main : ∀ (a b : ℤ) (p₁ p₂ : ℕ), p₁.Prime → p₂.Prime → p₁ < p₂ →
    (∀ x y : ℤ, y ^ 2 = x ^ 3 + a * x + b → 2 * |x| < p₁ → 2 * |y| < p₁ →
      (x.natAbs, y.natAbs) ∈ S a b p₁ ∩ S a b p₂) ∧
    (Disjoint (S a b p₁) (S a b p₂) →
      ∀ x y : ℤ, y ^ 2 = x ^ 3 + a * x + b → (p₁ : ℤ) ≤ 2 * |x| ∨ (p₁ : ℤ) ≤ 2 * |y|) := by
  sorry

end OMA.S_mo_363929_c2
