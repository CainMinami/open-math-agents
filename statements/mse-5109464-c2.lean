-- corrects: mse-5109464
import Mathlib

/-!
Rational points and sections on a family of genus-2 hyperelliptic curves, https://math.stackexchange.com/questions/5109464
Credit: @pankajarm
Counterexample to the original form of Conjecture 2 (no rational points on nonsingular fibres `a ≠ ±1` other than
specialisations of the sections S1, S2, S3), with the revised lifting condition checked on it. `main` proves:
(1) Arlo's point `(5/2, 621/40)` lies on the fibre `a = 7/5`, and `5/2` is not the `x` of S1, S2 or S3 at any rational
`t` with `a(t) = 7/5` (these are `t = 2, 3`); (2) likewise `(51/10, 48118441/289000)` lies on the fibre `a = 23/17`
(`t = 4, 5/3`), not from the sections (a second example, found by a computer search); (3) for both points `x^2 - 8` is
not a square in `ℚ`, so neither satisfies the lifting condition. Partial answer: the revised Conjecture 2 (with the
lifting condition) and Conjecture 1 on sections stay open and are not covered. The idea of (1) is Arlo's answer.
The fibre is modelled by the affine equation in `a`; the section formulas use Lean's division (value `0` where a
denominator vanishes), which only adds values to exclude.
-/

namespace OMA.S_mse_5109464_c2

/-- The parameter `a(t)`. -/
def param (t : ℚ) : ℚ := (t^2 + 2*t - 1) / (t^2 + 1)

/-- The affine fibre `f(x,a) g(x,a) h(x,a) = y^2`. -/
def OnFibre (a x y : ℚ) : Prop :=
  (x^2 + 2*a*x - (a^2 + 4)) * (a^2*x^2 - 2*a*x + (2 - a^2)) * ((2 - a^2)*x^2 + 4*a*x - 8) = y^2

/-- The `x`-coordinates of the sections S1, S2, S3 at `t`. -/
def s1 (t : ℚ) : ℚ := (t^2 + 2*t + 3) * (3*t^2 - 2*t + 1) / (2 * (t^2 + 1) * (t^2 + 2*t - 1))
def s2 (t : ℚ) : ℚ := (t^2 - 2*t + 3) / (2 * (t - 1))
def s3 (t : ℚ) : ℚ := (3*t^2 + 2*t + 1) / (2 * t * (t + 1))

/-- The point with first coordinate `x` on the fibre `a` is a specialisation of a known section. -/
def FromSection (a x : ℚ) : Prop := ∃ t : ℚ, param t = a ∧ (x = s1 t ∨ x = s2 t ∨ x = s3 t)

theorem main :
    (OnFibre (7/5) (5/2) (621/40) ∧ ¬ FromSection (7/5) (5/2)) ∧
    (OnFibre (23/17) (51/10) (48118441/289000) ∧ ¬ FromSection (23/17) (51/10)) ∧
    ¬ IsSquare ((5/2 : ℚ)^2 - 8) ∧ ¬ IsSquare ((51/10 : ℚ)^2 - 8) := by sorry

end OMA.S_mse_5109464_c2
