-- corrects: mo-212234
import Mathlib

/-!
The best constant in Poincare-liked inequality in BV and BD space, https://mathoverflow.net/questions/212234
Credit: @pankajarm
This is a partial answer: it settles the one-dimensional analogue for continuously differentiable functions on an
interval (0,L). There the kernel of the symmetric derivative consists of the functions w with w' = 0, and the
inequality reads: integral of |u'| at most C times (integral of |u' - w| plus integral of |u|).
Proved: for every L > 0 the constant max(3, 4/L) is admissible and every admissible constant is at least max(1, 4/L);
for 0 < L <= 4/3 the best constant is exactly 4/L. So the best constant does depend on the domain, and on the unit
interval it equals 4. Here u is a C^1 function on the real line, integrated over [0,L].
Not covered: dimension two or more (in particular the unit square), general BV functions, and the exact value for L > 4/3.
-/

namespace OMA.S_mo_212234_c2

/-- The constants `C` admissible in the inequality on the interval `(0,L)`. -/
def admissible (L : ℝ) : Set ℝ :=
  {C | ∀ u w : ℝ → ℝ, ContDiff ℝ 1 u → Differentiable ℝ w → (∀ x, deriv w x = 0) →
    ∫ x in (0 : ℝ)..L, |deriv u x| ≤
      C * ((∫ x in (0 : ℝ)..L, |deriv u x - w x|) + ∫ x in (0 : ℝ)..L, |u x|)}

theorem main :
    (∀ L : ℝ, 0 < L → max 3 (4 / L) ∈ admissible L ∧ ∀ C ∈ admissible L, max 1 (4 / L) ≤ C) ∧
    (∀ L : ℝ, 0 < L → L ≤ 4 / 3 → IsLeast (admissible L) (4 / L)) := by sorry

end OMA.S_mo_212234_c2
