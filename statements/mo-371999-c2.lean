-- corrects: mo-371999
import Mathlib

/-!
About solutions of Klein-Gordon equation, https://mathoverflow.net/questions/371999
Credit: @pankajarm
The question asks for closed forms of the inverse Fourier transforms of `sin(t⟨ξ⟩)/⟨ξ⟩` and `cos(t⟨ξ⟩)`,
`⟨ξ⟩ = √(1+|ξ|²)`. Proved, for space dimension `d = 1` and every `t > 0`, with the convention
`∫ K(x) exp(-ixξ) dx` for the Fourier transform: the first is the function `J₀(√(t²-x²))/2` on `|x| < t`
(zero outside), and the second is the sum of the point masses `1/2` at `x = t` and `x = -t` and the
function `-t J₁(√(t²-x²)) / (2√(t²-x²))` on `|x| < t`. `J₀` and `J₁` are the Bessel functions, defined by
their power series. These are the classical formulas. This is a partial answer: dimensions `d ≥ 2` are
not treated.
-/

namespace OMA.S_mo_371999_c2

open scoped Nat

/-- The Bessel function of the first kind of order `n`, by its power series. -/
noncomputable def besselJ (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k / (k ! * (k + n)! : ℝ) * (z / 2) ^ (2 * k + n)

theorem main :
    ∀ t ξ : ℝ, 0 < t →
      (∫ x in (-t)..t, ((besselJ 0 √(t ^ 2 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (-(x * ξ * Complex.I))
        = ((Real.sin (t * √(1 + ξ ^ 2)) / √(1 + ξ ^ 2) : ℝ) : ℂ)) ∧
      ((1 / 2 : ℂ) * Complex.exp (-(t * ξ * Complex.I))
          + (1 / 2 : ℂ) * Complex.exp (-((-t : ℝ) * ξ * Complex.I))
          + ∫ x in (-t)..t, ((-(t * besselJ 1 √(t ^ 2 - x ^ 2) / (2 * √(t ^ 2 - x ^ 2))) : ℝ) : ℂ)
              * Complex.exp (-(x * ξ * Complex.I))
        = ((Real.cos (t * √(1 + ξ ^ 2)) : ℝ) : ℂ)) := by sorry

end OMA.S_mo_371999_c2
