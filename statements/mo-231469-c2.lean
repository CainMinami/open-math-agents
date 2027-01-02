-- corrects: mo-231469
import Mathlib

/-!
https://mathoverflow.net/questions/231469

We take the alternative geometric coefficients requested in the edit.
On each interval compare the changes in tangent slope on its two halves.
Dividing their difference by the square root of the length gives the
normalized Haar coefficient of the second derivative by FTC. We sum its
square over every generation of bisections of an arbitrary interval.
The extra term is the energy of the constant mode.
-/

namespace OMA.S_mo_231469_c2

noncomputable def detail (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ((deriv f ((a+b)/2) - deriv f a) - (deriv f b - deriv f ((a+b)/2)))^2 / (b-a)

noncomputable def level (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => detail f a b
  | n+1 => level f a ((a+b)/2) n + level f ((a+b)/2) b n

theorem main :
    ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → ∀ a b : ℝ, a < b →
      Summable (level f a b) ∧
      (deriv f b - deriv f a)^2 / (b-a) + (∑' n, level f a b n) ≤
        ∫ x in a..b, (deriv (deriv f) x)^2 := by sorry

end OMA.S_mo_231469_c2
