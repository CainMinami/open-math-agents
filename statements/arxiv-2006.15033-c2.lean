-- corrects: arxiv-2006.15033
import Mathlib

/-!
# ABC flows are Beltrami fields, and some of them are integrable

Source: https://arxiv.org/abs/2006.15033
Credit: @pankajarm; Alberto Enciso, Daniel Peralta-Salas and Alvaro Romaniega, who discuss
Arnold's conjecture on the complexity of typical Beltrami fields; ABC flows are due to Arnold and Childress.

Construction and partial result. For all real `A B C`, the ABC field
`u = (A sin z + C cos y, B sin x + A cos z, C sin y + B cos x)` on `ℝ³` (periodic, so also on the
3-torus) satisfies `curl u = u` and `div u = 0`, with partial derivatives written as one-variable
derivatives. When `C = 0`, the function `H = B sin x + A cos z` is a first integral (`u · ∇H = 0`),
so these Beltrami fields are integrable: the conjecture can only concern typical fields.
Chaos of typical Beltrami fields is not covered.
-/

namespace OMA.S_arxiv_2006_15033_c2

/-- First component of the ABC field. -/
noncomputable def u1 (A B C x y z : ℝ) : ℝ := A * Real.sin z + C * Real.cos y

/-- Second component of the ABC field. -/
noncomputable def u2 (A B C x y z : ℝ) : ℝ := B * Real.sin x + A * Real.cos z

/-- Third component of the ABC field. -/
noncomputable def u3 (A B C x y z : ℝ) : ℝ := C * Real.sin y + B * Real.cos x

/-- The candidate first integral for `C = 0`. -/
noncomputable def H (A B x y z : ℝ) : ℝ := B * Real.sin x + A * Real.cos z

theorem main :
    ∀ A B C x y z : ℝ,
      (deriv (fun t => u3 A B C x t z) y - deriv (fun t => u2 A B C x y t) z = u1 A B C x y z) ∧
      (deriv (fun t => u1 A B C x y t) z - deriv (fun t => u3 A B C t y z) x = u2 A B C x y z) ∧
      (deriv (fun t => u2 A B C t y z) x - deriv (fun t => u1 A B C x t z) y = u3 A B C x y z) ∧
      (deriv (fun t => u1 A B C t y z) x + deriv (fun t => u2 A B C x t z) y +
        deriv (fun t => u3 A B C x y t) z = 0) ∧
      (C = 0 →
        u1 A B C x y z * deriv (fun t => H A B t y z) x +
          u2 A B C x y z * deriv (fun t => H A B x t z) y +
          u3 A B C x y z * deriv (fun t => H A B x y t) z = 0) := by
  sorry

end OMA.S_arxiv_2006_15033_c2
