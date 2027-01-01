-- corrects: mo-254545
import Mathlib

/-!
MathOverflow 254545 asks for results on the sign-changing wave equation.
We give a Cauchy instability theorem on the line with Ω = (-R,R) and f = 0.
Each of the three fields represents the restriction of u to a closed piece,
using differentiable extensions for the traces. The flux is a ∂ₓu.
Both u and its flux must agree at the two interfaces.

For every positive observation time, uniformly small displacement and
piecewise spatial derivative, even with zero initial velocity, allow
arbitrarily large displacement at the centre.
https://mathoverflow.net/questions/254545
-/

namespace OMA.S_mo_254545_c2

def OnPiece (a ε : ℝ) (D : Set ℝ) (u q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ D,
    (∀ t : ℝ, HasDerivAt (u t) (deriv (u t) x) x ∧
      q t x = a * deriv (u t) x ∧
      DifferentiableAt ℝ (fun s => u s x) t ∧
      HasDerivAt (deriv (fun s => u s x)) (deriv (q t) x) t ∧
      DifferentiableAt ℝ (q t) x) ∧
    |u 0 x| ≤ ε ∧ |deriv (u 0) x| ≤ ε ∧ deriv (fun s => u s x) 0 = 0

theorem main : ∀ R c T ε M : ℝ, 0 < R → 0 < c → 0 < T → 0 < ε → 0 < M →
    ∃ L U V p q r : ℝ → ℝ → ℝ,
      OnPiece 1 ε (Set.Iic (-R)) L p ∧
      OnPiece (-(c^2)) ε (Set.Icc (-R) R) U q ∧
      OnPiece 1 ε (Set.Ici R) V r ∧
      (∀ t, L t (-R) = U t (-R) ∧ p t (-R) = q t (-R) ∧
        U t R = V t R ∧ q t R = r t R) ∧
      M < U T 0 := by sorry

end OMA.S_mo_254545_c2
