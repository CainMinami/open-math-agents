-- corrects: mo-143924
import Mathlib

/-!
is this a known method for solving PDEs, https://mathoverflow.net/questions/143924
Credit: @pankajarm
The question solves `u_x = u² + v²`, `v_x = 2uv`, `u_x = v_y`, `u_y = v_x` by writing it as `dw/dz = w²` for `w = u + jv`, `j² = 1`.
Proved, for differentiable solutions: (1) on a convex open set `U` with base point `z₀`, `(u, v)` solves the system if and only if
`w(z) (1 - w(z₀)(z - z₀)) = w(z₀)` in the hyperbolic numbers for all `z` in `U`; (2) if moreover `u(z₀)² ≠ v(z₀)²`, the
solution is the one in the question, `w = -1/(z + c)` written in real form, for some `c = a + jb`; (3) the only solution on the whole plane is zero.
Background result: it shows that the method finds all solutions of this system, including those with `w(z₀)` a zero divisor that
`-1/(z + c)` misses. Whether the method is novel, and other algebras, are not addressed. The method is the question's (James S. Cook).
-/

namespace OMA.S_mo_143924_c2

/-- Multiplication of hyperbolic numbers `x + jy`, `j² = 1`. -/
def hmul (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 * w.1 + z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- `u, v` are differentiable at the points of `U` and solve the system there. -/
def Solves (U : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U, DifferentiableAt ℝ u p ∧ DifferentiableAt ℝ v p ∧
    fderiv ℝ u p (1, 0) = u p ^ 2 + v p ^ 2 ∧ fderiv ℝ v p (1, 0) = 2 * u p * v p ∧
    fderiv ℝ u p (1, 0) = fderiv ℝ v p (0, 1) ∧ fderiv ℝ u p (0, 1) = fderiv ℝ v p (1, 0)

theorem main :
    (∀ (U : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ), IsOpen U → Convex ℝ U → z₀ ∈ U →
      (Solves U u v ↔ ∀ z ∈ U, hmul (u z, v z) ((1, 0) - hmul (u z₀, v z₀) (z - z₀)) = (u z₀, v z₀)) ∧
      (Solves U u v → u z₀ ^ 2 ≠ v z₀ ^ 2 → ∃ a b : ℝ, ∀ z ∈ U,
        (z.1 + a) ^ 2 - (z.2 + b) ^ 2 ≠ 0 ∧
        u z = -(z.1 + a) / ((z.1 + a) ^ 2 - (z.2 + b) ^ 2) ∧
        v z = (z.2 + b) / ((z.1 + a) ^ 2 - (z.2 + b) ^ 2))) ∧
    ∀ u v : ℝ × ℝ → ℝ, Solves Set.univ u v ↔ u = 0 ∧ v = 0 := by sorry

end OMA.S_mo_143924_c2
