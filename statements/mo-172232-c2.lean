-- corrects: mo-172232
import Mathlib

/-! # Well-posedness of a certain linear Cauchy-problem
Source: https://mathoverflow.net/questions/172232

The question asks about existence, uniqueness and growth of solutions of the linear Cauchy problem
`(∂²_t + a(t,x) ∂_t + ∑_j b_j(t,x) ∂_{x_j}) u = h`, `u(0,x) = u₀(x)`, `∂_t u(0,x) = u₁(x)`, for
coefficients that are not assumed analytic.

Credit: corrected statement: @TataSatyaPratheek. The question has no answer on MathOverflow.

What was corrected (review issue #362198, supplementing the recorded report #187099): the previous
edition `mo-172232` claimed non-uniqueness with no condition at all on the coefficient `a`, and its
witness used the coefficient `-2/t`, singular at the initial time (with Lean's `-2/0 = 0`). Here
`a` is required to be continuous, the weakest of the regularity conditions named in #187099; `Sol`
and the rest of `main` are unchanged. -/
namespace OMA.S_mo_172232_c2

/-- One spatial dimension, homogeneous equation and zero Cauchy data. -/
def Sol (a b u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
  (∀ t x, deriv (fun s => deriv (fun r => u r x) s) t +
    a t x * deriv (fun r => u r x) t + b t x * deriv (u t) x = 0) ∧
  (∀ x, u 0 x = 0 ∧ deriv (fun r => u r x) 0 = 0)

/-- With a continuous coefficient `a` (and vanishing spatial transport coefficient), two solutions
with zero Cauchy data differ at some positive time. -/
theorem main : ∃ (a u v : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => a p.1 p.2) ∧
  Sol a (fun _ _ => 0) u ∧ Sol a (fun _ _ => 0) v ∧ ∃ t > 0, ∃ x, u t x ≠ v t x := by sorry
end OMA.S_mo_172232_c2
