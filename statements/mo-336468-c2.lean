-- corrects: mo-336468
import Mathlib

/-!
https://mathoverflow.net/questions/336468
For primitive integral short models over ℚ, arbitrarily large archimedean
|j| alone cannot force or exclude rational two-torsion. On a nonsingular
short model the nonidentity points killed by two are precisely (x,0)
with x a root of the cubic.
-/
namespace OMA.S_mo_336468_c2

def large (M : ℝ) (A B : ℤ) : Prop :=
  IsCoprime A B ∧ 4*A^3 + 27*B^2 ≠ 0 ∧
    M < |1728 * (4*(A : ℝ)^3) / (4*(A : ℝ)^3 + 27*(B : ℝ)^2)|

def hasTwo (A B : ℤ) : Prop :=
  ∃ x : ℚ, x^3 + A*x + B = 0

theorem main : ∀ M : ℝ,
    (∃ A B : ℤ, large M A B ∧ hasTwo A B) ∧
    (∃ A B : ℤ, large M A B ∧ ¬ hasTwo A B) := by sorry

end OMA.S_mo_336468_c2
