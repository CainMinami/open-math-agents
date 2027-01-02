-- corrects: mo-179951
import Mathlib

/-!
Stationary point processes with arbitrarily slow decorrelation, https://mathoverflow.net/questions/179951
Credit: @pankajarm
Partial answer to the question's second half, "on a given scale (say 1 - ρ₂(r) = Θ(1/r²))". For each
`a ≥ 1` take the admissible determinantal symbol `φ_a = (1/a)·1_{(0,a)}`, translation-invariant kernel
`K_a(r) = ∫ φ_a(u) e^{2πiru} du` and deficit `1 - ρ₂(r) = |K_a(r)|²`. `main` proves: `0 ≤ φ_a ≤ 1`,
`K_a(0) = 1` (intensity one), `K_a(r) = (e^{2πira} - 1)/(2πira)`, `|K_a(r)|² = sin²(πar)/(πar)²`, that
this vanishes exactly at `r = m/a` for every nonzero integer `m`, and `|K_a(r)|² ≤ 1/(π²a²r²)`. So on
the `1/r²` scale the deficit need not be `Θ(1/r²)` (it has infinitely many exact zeros) and its
envelope constant `1/(π²a²)` can be made as small as one likes.
Not covered: existence of the determinantal process from its kernel (Soshnikov's theorem), decay
slower than every prescribed rate, and all Cox-process constructions.
-/

namespace OMA.S_mo_179951_c2

open Complex

/-- The box symbol `φ_a = (1/a)·1_{(0,a)}`: admissible (values in `[0,1]`) for `a ≥ 1`. -/
noncomputable def symbol (a u : ℝ) : ℝ := if 0 < u ∧ u < a then 1 / a else 0

/-- The translation-invariant kernel `K_a(r) = ∫ φ_a(u) e^{2πiru} du`. -/
noncomputable def kernel (a r : ℝ) : ℂ :=
  (1 / (a : ℂ)) * ∫ u in (0 : ℝ)..a, Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))

/-- The pair correlation deficit `1 - ρ₂(r) = |K_a(r)|²`. -/
noncomputable def deficit (a r : ℝ) : ℝ := ‖kernel a r‖ ^ 2

theorem main : ∀ a : ℝ, 1 ≤ a →
    (∀ u : ℝ, 0 ≤ symbol a u ∧ symbol a u ≤ 1)
    ∧ kernel a 0 = 1
    ∧ (∀ r : ℝ, r ≠ 0 → kernel a r =
        (Complex.exp (((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I) - 1) /
          (((2 * Real.pi * r * a : ℝ) : ℂ) * Complex.I))
    ∧ (∀ r : ℝ, r ≠ 0 →
        deficit a r = Real.sin (Real.pi * a * r) ^ 2 / (Real.pi * a * r) ^ 2)
    ∧ (∀ m : ℤ, m ≠ 0 → deficit a (m / a) = 0)
    ∧ (∀ r : ℝ, r ≠ 0 → deficit a r ≤ 1 / (Real.pi ^ 2 * a ^ 2 * r ^ 2)) := by sorry

end OMA.S_mo_179951_c2
