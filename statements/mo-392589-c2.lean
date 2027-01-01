-- corrects: mo-392589
import Mathlib

/-!
MathOverflow 392589, questions (1) and (2). We use elliptic polylogarithms
as the special functions. For (2) we allow complex θ = πT/(4K) and nome q.
The two exponential bounds hold automatically for real θ and ‖q‖ < 1.
This evaluates the series independently of the proposed Jacobi substitution.
-/
namespace OMA.S_mo_392589_c2

open Real

/-- Real E₄ words on y² = x⁴ + 1 in the alphabet ψ₀(0), ψ₁(c),
with a final ψ₀(0) to avoid basepoint regularization. See arXiv:1712.07089,
(7.22–23). Ordering the roots as u, ū, -u, -ū with u = exp(iπ/4)
gives c₄ = √(2u · 2ū)/2 = 1. none denotes ψ₀(0), some c denotes ψ₁(c). -/
noncomputable def E₄ : List (Option ℝ) → ℝ → ℝ
  | [], z => ∫ t in (0 : ℝ)..z, 1 / √(1 + t ^ 4)
  | none :: w, z => ∫ t in (0 : ℝ)..z, E₄ w t / √(1 + t ^ 4)
  | some c :: w, z => ∫ t in (0 : ℝ)..z, E₄ w t / (t - c)

/-- Depth-one elliptic polylogarithm ELi of arXiv:1606.09457, §2.1,
with both summation indices starting at one. -/
noncomputable def ELi (a b : ℕ) (x y q : ℂ) : ℂ :=
  ∑' j : ℕ, ∑' k : ℕ, x ^ (j+1) / ((j+1 : ℂ) ^ a) *
    (y ^ (k+1) / ((k+1 : ℂ) ^ b)) * q ^ ((j+1)*(k+1))

theorem main :
    (∫ x in (0 : ℝ)..1, log x / √(1 + x ^ 4)) = -E₄ [some 0] 1 ∧
    ∀ q θ : ℂ, ‖q‖ < 1 →
      ‖Complex.exp (θ * Complex.I) * q‖ ≤ 1 →
      ‖Complex.exp (-(θ * Complex.I)) * q‖ ≤ 1 →
      HasSum (fun j : ℕ => q ^ (j+1) / (1 + q ^ (j+1)) *
        Complex.sin ((j+1 : ℂ) * θ) / (j+1 : ℂ)^2)
        ((ELi 2 0 (Complex.exp (-(θ * Complex.I))) (-1) q -
          ELi 2 0 (Complex.exp (θ * Complex.I)) (-1) q) / (2 * Complex.I)) := by
  sorry

end OMA.S_mo_392589_c2
