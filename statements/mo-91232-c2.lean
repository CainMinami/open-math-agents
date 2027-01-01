-- corrects: mo-91232
import Mathlib

/-!
# A differential Christoffel–Darboux formula for phased Hermite sums

For https://mathoverflow.net/questions/91232 we allow any complex multiplier z,
in particular Complex.I and Complex.exp (Complex.I * θ). The first-order
operator on the kernel leaves only the two top-degree products. For z = 1
the derivative drops out, giving the usual identity. For z = i this gives
a first-order inhomogeneous equation with no lower sums on the right.
-/

namespace OMA.S_mo_91232_c2

noncomputable section

/-- Physicists' Hermite polynomials. -/
def H : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * H (n + 1) x - 2 * (n + 1 : ℂ) * H n x

def kernel (n : ℕ) (z x y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), z ^ k * H k x * H k y / (2 ^ k * (k.factorial : ℂ))

theorem main : ∀ (n : ℕ) (z x y : ℂ),
    2 * (z ^ 2 * x - z * y) * kernel n z x y -
      (z ^ 2 - 1) * deriv (fun t => kernel n z t y) x =
    z ^ n * (z ^ 2 * H (n + 1) x * H n y - z * H n x * H (n + 1) y) /
      (2 ^ n * (n.factorial : ℂ)) := by sorry

end
end OMA.S_mo_91232_c2
