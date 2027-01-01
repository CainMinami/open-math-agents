-- corrects: mo-372134
import Mathlib

/-!
For the curve of https://mathoverflow.net/questions/372134 we determine the
integral points on the bounded real component and restrict every odd integral
abscissa. In particular an odd abscissa in the class 3 mod 4 obstructs
perfectness. We use the affine chart of the given model, clearing denominators
by working over ℚ with integral coordinates.
-/
namespace OMA.S_mo_372134_c2

def IntegralPoint (n : ℕ) (x y : ℤ) : Prop :=
  let s : ℚ := ArithmeticFunction.sigma 1 n
  (y : ℚ)^2 = x * ((x : ℚ) - s / 2) * ((x : ℚ) + s / n)

theorem main : ∀ n : ℕ, Odd n → ArithmeticFunction.sigma 1 n = 2 * n →
    (∀ x y : ℤ, x ≤ 0 → (IntegralPoint n x y ↔ (x = -2 ∨ x = 0) ∧ y = 0)) ∧
    (∀ x y : ℤ, IntegralPoint n x y → Odd x → x % 4 = 1) := by sorry

end OMA.S_mo_372134_c2
