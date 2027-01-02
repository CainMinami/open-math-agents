-- corrects: mo-358964
import Mathlib

/-!
Can a polynomial family of curves be identified by a polynomial satisfied by its derivatives?,
https://mathoverflow.net/questions/358964
Credit: @pankajarm
Relations that are linear in the tangent vector, `p(x,y) x' + q(x,y) y' = 0` with real polynomials `p, q`, the case singled out
in Robert Bryant's comment. Curves are differentiable maps `t ↦ (x t, y t)` from `ℝ` to the plane. Proved:
(1) a sufficient test that reconstructs the family: if a polynomial `M` satisfies `∂M/∂x = g p` and `∂M/∂y = g q` for some
polynomial `g` (an integrating factor), then `M` is constant along every curve satisfying the relation, and every curve on which
`M` is constant and `g` has no zero satisfies the relation, so there the family is `M(x,y) - a = 0`;
(2) not every polynomial relation comes from a polynomial family: the curves satisfying `y' = y x'` are exactly those with
`y = c exp x` for a constant `c`, and for `c ≠ 0` no nonzero polynomial in `x, y` vanishes on any piece
`{(t, c exp t) : u < t < v}` of such a graph.
This is a partial answer: no test that is both necessary and sufficient is given, and relations of higher degree in `(x', y')`,
such as the asker's of degree 8, are not covered.
-/

namespace OMA.S_mo_358964_c2

open Polynomial

theorem main :
    (∀ p q g M : ℝ[X][X],
      (∀ x y, deriv (fun s => evalEval s y M) x = evalEval x y g * evalEval x y p) →
      (∀ x y, deriv (fun s => evalEval x s M) y = evalEval x y g * evalEval x y q) →
      ∀ x y : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ y →
        ((∀ t, evalEval (x t) (y t) p * deriv x t + evalEval (x t) (y t) q * deriv y t = 0) →
          ∃ a, ∀ t, evalEval (x t) (y t) M = a) ∧
        ((∃ a, ∀ t, evalEval (x t) (y t) M = a) → (∀ t, evalEval (x t) (y t) g ≠ 0) →
          ∀ t, evalEval (x t) (y t) p * deriv x t + evalEval (x t) (y t) q * deriv y t = 0)) ∧
    (∀ x y : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ y →
      ((∀ t, deriv y t = y t * deriv x t) ↔ ∃ c, ∀ t, y t = c * Real.exp (x t))) ∧
    (∀ P : ℝ[X][X], P ≠ 0 → ∀ c u v : ℝ, c ≠ 0 → u < v →
      ∃ t, u < t ∧ t < v ∧ evalEval t (c * Real.exp t) P ≠ 0) := by sorry

end OMA.S_mo_358964_c2
