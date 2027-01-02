-- corrects: mo-507483
import Mathlib

/-!
# The bound for the functions with shifted Legendre coefficients

F. Jatpil asks at https://mathoverflow.net/questions/507483 whether
the absolute value of these functions is at most one on the closed unit interval.
The statement mo-507483 restricted the bound to degrees at most four.
This version quantifies over every natural number, including zero, where the sum is empty.
The sum starts at one, so each real exponent is positive and the powers vanish at zero.
-/

namespace OMA.S_mo_507483_c2

def k (n j : ℕ) : ℤ :=
  (-1) ^ (n + j + 1) * (n.choose j : ℤ) * ((n + j).choose j : ℤ)

noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * x ^ ((1 : ℝ) / (j : ℝ))

theorem main : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f n x| ≤ 1 := by
  sorry

end OMA.S_mo_507483_c2
