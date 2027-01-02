-- corrects: mo-277570
import Mathlib

/-!
A cubic system with two nested limit cycles with opposite orientations(2),
https://mathoverflow.net/questions/277570
Credit: @pankajarm
A cubic field `x' = P, y' = Q` is given by the ten coefficients of `P` and of `Q` (all monomials of degree
at most three). The circle `x² + y² = a` is a closed orbit when the radial part `x P + y Q` vanishes on it and
the angular part `x Q - y P` has no zero on it; the sign of the angular part is the orientation. Proved,
following Pietro Majer's comment: if two concentric circles are closed orbits with opposite orientations,
then the field has a zero strictly between them. So no cubic example can use two concentric circles.
This is a partial answer: closed orbits that are not concentric circles are not covered.
-/

namespace OMA.S_mo_277570_c2

/-- The polynomial of degree at most three with coefficients `c`. -/
def cubic (c : Fin 10 → ℝ) (x y : ℝ) : ℝ :=
  c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * x * y + c 5 * y ^ 2 +
    c 6 * x ^ 3 + c 7 * x ^ 2 * y + c 8 * x * y ^ 2 + c 9 * y ^ 3

/-- Radial part `x P + y Q` of the field `(P, Q)`. -/
def radial (c d : Fin 10 → ℝ) (x y : ℝ) : ℝ := x * cubic c x y + y * cubic d x y

/-- Angular part `x Q - y P` of the field `(P, Q)`. -/
def angular (c d : Fin 10 → ℝ) (x y : ℝ) : ℝ := x * cubic d x y - y * cubic c x y

theorem main : ∀ (c d : Fin 10 → ℝ) (a b : ℝ), 0 < a → a < b →
    (∀ x y, x ^ 2 + y ^ 2 = a → radial c d x y = 0) →
    (∀ x y, x ^ 2 + y ^ 2 = b → radial c d x y = 0) →
    (((∀ x y, x ^ 2 + y ^ 2 = a → 0 < angular c d x y) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → angular c d x y < 0)) ∨
      ((∀ x y, x ^ 2 + y ^ 2 = a → angular c d x y < 0) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → 0 < angular c d x y))) →
    ∃ x y, a < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < b ∧ cubic c x y = 0 ∧ cubic d x y = 0 := by
  sorry

end OMA.S_mo_277570_c2
