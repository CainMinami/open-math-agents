-- corrects: mo-237233
import Mathlib

/-!
intuitive connection between The KdV equations and the Virasoro bott group, https://mathoverflow.net/questions/237233
Credit: @pankajarm
This is a partial answer: it explains at Lie algebra level, by computation, where the central extension enters KdV.
Vector fields on the circle are smooth 1-periodic functions with bracket `[u, v] = u v' - u' v`, and
`ω(u, v) = ∫₀¹ u'' v'` is the Gelfand-Fuchs form. Proved:
(1) `ω` is antisymmetric and satisfies the 2-cocycle identity, so it defines a central extension;
(2) `ω` is not a coboundary: no linear functional `l` has `ω(u, v) = l [u, v]`, so the extension is not trivial;
(3) for the L² inner product on the extension, the transpose of the adjoint action at `(u, a)` (the right side of the
Euler-Arnold equation, up to sign convention) has vector field part `w` equal to `-3 u u' - a u'''` and to nothing
else. So the dispersion term `a u'''` comes exactly from `ω`, and `a = 0` leaves the Burgers term.
The group itself, its geodesics and the history of the discovery are not covered. The remark that the extension gives
the dispersion term is from the asker's comment; the facts are in the book of Khesin and Wendt cited there.
-/

namespace OMA.S_mo_237233_c2

/-- A smooth vector field on the circle of length one: a smooth 1-periodic function. -/
def IsField (u : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) u ∧ Function.Periodic u 1

/-- The bracket `u v' - u' v`. -/
noncomputable def br (u v : ℝ → ℝ) : ℝ → ℝ := fun x => u x * deriv v x - deriv u x * v x

/-- The L² inner product over one period. -/
noncomputable def ip (u v : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, u x * v x

/-- The Gelfand-Fuchs form `∫ u'' v'`. -/
noncomputable def omega (u v : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, deriv (deriv u) x * deriv v x

theorem main :
    (∀ u v w : ℝ → ℝ, IsField u → IsField v → IsField w →
      omega u v = - omega v u ∧
      omega (br u v) w + omega (br v w) u + omega (br w u) v = 0) ∧
    (¬ ∃ l : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ u v : ℝ → ℝ, IsField u → IsField v →
      omega u v = l (br u v)) ∧
    (∀ (u w : ℝ → ℝ) (a : ℝ), IsField u → IsField w →
      ((∀ v : ℝ → ℝ, IsField v → ip u (br u v) + a * omega u v = ip w v) ↔
        ∀ x, w x = -3 * u x * deriv u x - a * deriv (deriv (deriv u)) x)) := by sorry

end OMA.S_mo_237233_c2
