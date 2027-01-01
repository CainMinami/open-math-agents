-- corrects: mo-506109
import Mathlib

/-!
# A published prime-density equation equivalent to MathOverflow 506109

The answer is yes. As identified in https://mathoverflow.net/a/516478,
Susan H. Marshall and Donald R. Smith, *Feedback, Control, and the Distribution
of Prime Numbers*, Mathematics Magazine 86 (2013), 189–203,
https://doi.org/10.4169/math.mag.86.3.189, p. 189, equation (1), explicitly
model prime density by the square-root equation on the right below.

The citation supplies the historical evidence. The theorem checks the mathematical
identification with https://mathoverflow.net/questions/506109 for every candidate
density P on every positive tail, including the sieve cutoff a = 2. The independent
variable changes by x = u², while the density itself stays the same. Both sides
require an actual derivative wherever the equation is imposed.
-/

namespace OMA.S_mo_506109_c2

theorem main : ∀ (P : ℝ → ℝ) (a : ℝ), 0 < a →
    ((∀ u : ℝ, a ≤ u → DifferentiableAt ℝ P (u ^ 2) ∧
      -2 * u ^ 2 * deriv P (u ^ 2) = P u * P (u ^ 2)) ↔
    (∀ x : ℝ, a ^ 2 ≤ x →
      HasDerivAt P (-P x * P (Real.sqrt x) / (2 * x)) x)) := by sorry

end OMA.S_mo_506109_c2
