-- corrects: mo-413968
import Mathlib

/-!
Vortex equation on Riemann surface and a similar equation, https://mathoverflow.net/questions/413968
Credit: @pankajarm

Partial answer, on the whole plane `ℂ` with coordinate `z` (trivial bundle, `ω = λ (i/2) dz ∧ dz̄`,
a unitary connection `A = α dz̄ - ᾱ dz` given by `α`, so `∂̄_A φ = ∂̄φ + α φ` and
`F_A = (∂α + ∂̄ᾱ) dz ∧ dz̄`). If `(φ, α)` is `C¹` and solves (1) with constant `a` and `g` is `C²` real,
put `ψ = e^{-g/2} φ` and `β = α + (∂̄g)/2`. Then `e^g |ψ|² = |φ|²`, and `(ψ, β)` solves (2) with
constant `b` exactly when `∂∂̄g = λ (b - a) / 8` everywhere; so `a = b` works iff `g` is harmonic.
Global questions (on a compact surface this forces `b = a` and `g` constant) are not covered.
-/

namespace OMA.S_mo_413968_c2

open Complex

/-- `∂f/∂z̄` in real coordinates `z = x + i y`. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- `∂f/∂z` in real coordinates `z = x + i y`. -/
noncomputable def del (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- Coefficient of `dz ∧ dz̄` in the curvature of the unitary connection `α dz̄ - ᾱ dz`. -/
noncomputable def curv (α : ℂ → ℂ) (z : ℂ) : ℂ :=
  del α z + dbar (fun w => (starRingEnd ℂ) (α w)) z

/-- Local form of `∂̄_A φ = 0`, `F_A = (i/4)(w |φ|² - a) ω` with `ω = λ (i/2) dz ∧ dz̄`;
`w = 1` gives system (1), `w = e^g` gives system (2). -/
def IsSol (lam w : ℂ → ℝ) (a : ℝ) (φ α : ℂ → ℂ) : Prop :=
  ∀ z, dbar φ z + α z * φ z = 0 ∧
    curv α z = -((lam z : ℂ) / 8) * ((w z : ℂ) * (‖φ z‖ : ℂ) ^ 2 - a)

theorem main :
    ∀ (lam g : ℂ → ℝ) (a b : ℝ) (φ α : ℂ → ℂ),
      ContDiff ℝ 2 g → ContDiff ℝ 1 φ → ContDiff ℝ 1 α →
      IsSol lam (fun _ => 1) a φ α →
      let ψ : ℂ → ℂ := fun z => (Real.exp (-g z / 2) : ℂ) * φ z
      let β : ℂ → ℂ := fun z => α z + dbar (fun w => (g w : ℂ)) z / 2
      (∀ z, Real.exp (g z) * ‖ψ z‖ ^ 2 = ‖φ z‖ ^ 2) ∧
      (IsSol lam (fun z => Real.exp (g z)) b ψ β ↔
        ∀ z, del (dbar (fun w => (g w : ℂ))) z = (lam z : ℂ) * (b - a) / 8) := by sorry

end OMA.S_mo_413968_c2
