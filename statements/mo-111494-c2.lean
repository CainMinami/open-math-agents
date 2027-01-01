-- corrects: mo-111494
import Mathlib

/-!
Non-zero, divergence-free vector fields on 2-torus, https://mathoverflow.net/questions/111494
Credit: @pankajarm
The torus is `ℝ²/ℤ²`, and functions, fields and maps on it are given by their lifts to `ℝ²`. `X h a b` is the field with
`i_X μ = dh + a dθ + b dζ`. The question says that for `b = 0` the map `Ψ(θ, ζ) = (θ + h/a, ζ)` (its `φ⁻¹`) solves the
problem. Proved, for smooth periodic `h` and `a ≠ 0`, `b = 0`:
(1) `Ψ` commutes with integer translations, and its derivative sends `X` to `1 + h_θ/a` times the constant field `(0, -a)`;
(2) if `a + h_θ` has no zero, then `Ψ` is a bijection of `ℝ²`, so there it straightens `X` up to rescaling by a nowhere
zero function;
(3) this extra condition cannot be dropped: for `a = 1` and `h = sin(2π(ζ + sin 2πθ))` the field `X` has no zero, but `Ψ`
maps two different points of the torus to the same point, so it is not a diffeomorphism.
This is a partial answer: it corrects the first progress item of the question. Whether another diffeomorphism works in case
(3), and the case where `a` and `b` are both nonzero, are not covered.
-/

namespace OMA.S_mo_111494_c2

open scoped ContDiff

/-- Partial derivative in `θ`. -/
noncomputable def dθ (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => h (s, p.2)) p.1

/-- Partial derivative in `ζ`. -/
noncomputable def dζ (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => h (p.1, s)) p.2

/-- The field `X` with `X₁ dζ - X₂ dθ = dh + a dθ + b dζ`. -/
noncomputable def X (h : ℝ × ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (dζ h p + b, -(dθ h p + a))

/-- The map proposed in the question for `b = 0`. -/
noncomputable def Ψ (h : ℝ × ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + h p / a, p.2)

/-- `h` is the lift of a function on the torus. -/
def Periodic (h : ℝ × ℝ → ℝ) : Prop := ∀ (p : ℝ × ℝ) (m n : ℤ), h (p.1 + m, p.2 + n) = h p

theorem main :
    (∀ (h : ℝ × ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ h → Periodic h → a ≠ 0 →
      (∀ (p : ℝ × ℝ) (m n : ℤ), Ψ h a (p.1 + m, p.2 + n) = ((Ψ h a p).1 + m, (Ψ h a p).2 + n)) ∧
      (∀ p, fderiv ℝ (Ψ h a) p (X h a 0 p) = (1 + dθ h p / a) • ((0, -a) : ℝ × ℝ)) ∧
      ((∀ p, a + dθ h p ≠ 0) → Function.Bijective (Ψ h a))) ∧
    (∃ h : ℝ × ℝ → ℝ, (∀ p, h p = Real.sin (2 * Real.pi * (p.2 + Real.sin (2 * Real.pi * p.1)))) ∧
      ContDiff ℝ ∞ h ∧ Periodic h ∧ (∀ p, X h 1 0 p ≠ 0) ∧
      ∃ p q : ℝ × ℝ, (∀ m : ℤ, p.1 - q.1 ≠ m) ∧ Ψ h 1 p = Ψ h 1 q) := by sorry

end OMA.S_mo_111494_c2
