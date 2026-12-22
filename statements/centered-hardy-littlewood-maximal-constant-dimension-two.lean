import Mathlib

/-!
# Optimal weak-type (1,1) constant for the centered Hardy-Littlewood maximal operator on squares in R^2

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/47a.md
Credit: @thewalkingperson

The source defines, for f in L^1(R^2),
  M_2 f(x) = sup_{r > 0} (1 / |Q(x,r)|) * integral over Q(x,r) of |f(y)| dy,
where Q(x,r) = x + [-r,r]^2 is the closed axis-parallel square of sidelength 2r centered at x,
and |.| is two-dimensional Lebesgue measure. Let c_2 be the smallest real constant such that
for every f in L^1(R^2) and every alpha > 0,
  alpha * |{x in R^2 : M_2 f(x) >= alpha}| <= c_2 * ||f||_1.

The source asks to determine the exact value of c_2, which is open. The source records the
established bounds c_2 >= 3/4 - sqrt(2)/4 + sqrt(6)/2 (Aldaz) and c_2 <= 4 (Vitali covering).
This file states those bounds for the constant defined above.
-/

namespace OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two

open MeasureTheory

/-- The closed axis-parallel square `Q(x, r) = x + [-r, r]^2` in `R^2`. -/
def cube (x : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∀ i, |y i - x i| ≤ r}

/-- The centered Hardy-Littlewood maximal operator on axis-parallel squares in `R^2`,
as an extended nonnegative real number. -/
noncomputable def maximal (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ENNReal :=
  ⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal ((∫ y in cube x r, |f y|) / (volume (cube x r)).toReal)

/-- `C` is an admissible weak-type `(1,1)` constant for `M_2`. -/
def Admissible (C : ℝ) : Prop :=
  ∀ (f : (Fin 2 → ℝ) → ℝ), Integrable f volume → ∀ α : ℝ, 0 < α →
    ENNReal.ofReal α * volume {x : Fin 2 → ℝ | ENNReal.ofReal α ≤ maximal f x} ≤
      ENNReal.ofReal (C * ∫ x, |f x|)

/-- The optimal weak-type `(1,1)` constant `c_2`: the smallest admissible constant. -/
noncomputable def c2 : ℝ := sInf {C : ℝ | Admissible C}

theorem main :
    (3 / 4 - Real.sqrt 2 / 4 + Real.sqrt 6 / 2 : ℝ) ≤ c2 ∧ c2 ≤ 4 := by
  sorry

end OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two
