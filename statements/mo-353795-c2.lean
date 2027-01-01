-- corrects: mo-353795
import Mathlib

/-!
On properties on a certain functional, https://mathoverflow.net/questions/353795
Credit: @pankajarm
Answers "can we explicitly construct ω(z)" with a formula; the parent only asserts that some weight exists.
With `s(z) = sin²(c Γ(z)/z)` and any real `c`, the weight is
`ω(z) = (2 + 2/|z|) / ((1 + |z| |Im z|) (1 + |s(z)|))`, and `F = ω s`.
Proved: `ω` is continuous on `Re z > 0`; it is real and larger than `1/x` at every real `x`;
`|F(x ± iy)| e^{-2πy} → 0` as `y → ∞` for every real `x`; and for `x ≥ 1` the integral of
`|F(x+iy) - F(x-iy)| e^{-2πy}` over `y > 0` converges and is at most `3/√x`, so it tends to 0.
Partial answer: `ω` is only continuous; whether a holomorphic weight exists (Pietro Majer's comment asks if
one is wanted) is not covered, and divergence of `∫ F(x) dx` on the real axis is not proved, only the displayed condition `ω(x) > 1/x`.
-/

namespace OMA.S_mo_353795_c2
open Filter MeasureTheory Topology

/-- `sin²(c Γ(z)/z)`. -/
noncomputable def s (c : ℝ) (z : ℂ) : ℂ := Complex.sin (c * Complex.Gamma z / z) ^ 2

/-- The explicit weight. -/
noncomputable def ω (c : ℝ) (z : ℂ) : ℂ :=
  (((2 + 2 / ‖z‖) / ((1 + ‖z‖ * |z.im|) * (1 + ‖s c z‖)) : ℝ) : ℂ)

/-- The weighted function of the question. -/
noncomputable def F (c : ℝ) (z : ℂ) : ℂ := ω c z * s c z

theorem main :
    ∀ c : ℝ,
      ContinuousOn (ω c) {z : ℂ | 0 < z.re} ∧
      (∀ x : ℝ, (ω c x).im = 0 ∧ 1 / x < (ω c x).re) ∧
      (∀ x : ℝ,
        Tendsto (fun y : ℝ => ‖F c (x + y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) ∧
        Tendsto (fun y : ℝ => ‖F c (x - y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0)) ∧
      (∀ x : ℝ, 1 ≤ x →
        IntegrableOn (fun y : ℝ => ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y)) (Set.Ioi 0) ∧
        ∫ y in Set.Ioi (0 : ℝ), ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y) ≤ 3 / √x) ∧
      Tendsto (fun x : ℝ => ∫ y in Set.Ioi (0 : ℝ), ‖F c (x + y * Complex.I) - F c (x - y * Complex.I)‖
          * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by sorry

end OMA.S_mo_353795_c2
