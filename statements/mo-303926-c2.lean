-- corrects: mo-303926
import Mathlib

/-!
MathOverflow 303926. As clarified by the author, count distinct points on each
ray, allowing repeated traversal. Closed rays include the origin, so the
identically zero curve is treated separately. The spectral test uses L²
synthesis and the essential limit at each point before differentiation.
It requires no pointwise convergence of differentiated Fourier series.
-/
namespace OMA.S_mo_303926_c2
open MeasureTheory Filter
open scoped Topology Real
noncomputable section
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev PeriodCircle := AddCircle (2 * π)

def signal (x : C(PeriodCircle, ℝ)) (t : ℝ) := x t

def coeff (x : C(PeriodCircle, ℝ)) : ℤ → ℂ :=
  fourierCoeff (fun t : PeriodCircle => (x t : ℂ))

def synthesis (c : ℤ → ℂ) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _) :=
  ∑' n : ℤ, c n • fourierLp 2 n

def value (c : ℤ → ℂ) (t : ℝ) : ℝ :=
  (limUnder (𝓝 (t : PeriodCircle) ⊓ ae AddCircle.haarAddCircle) (synthesis c)).re

def starCurve (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    ∃! r : ℝ, 0 ≤ r ∧ ∃ t, f t = r * a ∧ deriv f t = r * b

/-- Test axis crossings and rule out unequal positive dilates.
No existence test for any oblique direction is needed. -/
def criterion (c : ℤ → ℂ) : Prop :=
  let y := value c
  (∀ t, y t = 0) ∨
    (∀ t, y t = 0 → deriv y t ≠ 0) ∧
    (∀ a : ℝ, a ≠ 0 → ∃ t, 0 < y t / a) ∧
    (∀ b : ℝ, b ≠ 0 → ∃ t, y t = 0 ∧ 0 < deriv y t / b) ∧
    (∀ s t r : ℝ, 0 < r → y s = r * y t → deriv y s = r * deriv y t → r = 1)

theorem main : ∀ x : C(PeriodCircle, ℝ), Differentiable ℝ (signal x) →
    (starCurve (signal x) ↔ criterion (coeff x)) := by sorry

end
end OMA.S_mo_303926_c2
