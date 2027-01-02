-- corrects: mo-239649
import Mathlib

/-!
Integral Expression in Complex Dynamics, https://mathoverflow.net/questions/239649
Credit: @pankajarm
Closed form for the real integral of the question. Let `φ = f/g` with `f, g` coprime real polynomials (any degree)
and suppose that `Q = g - i f` has only simple zeros. Then the mean over `P^1(ℝ)` of the squared chordal
distance between `φ(x)` and `x`, for the measure `dx/(π(1+x²))`, equals
`1/2 + Im ∑ 2 g(a) / (Q'(a) (a - i)²)`, the sum over the zeros `a` of `Q` in the lower half plane (these are
the solutions of `φ(a) = -i` there). In particular the mean is exactly `1/2` when all zeros of `Q` lie in the
upper half plane. Points of `P^1(ℝ)` are homogeneous coordinate pairs, so poles of `φ` need no special treatment.
This is a partial answer: the complex integral against the Fubini-Study form, maps for which `Q` has a
multiple zero, and the question of earlier references are not covered.
-/

namespace OMA.S_mo_239649_c2

open Polynomial

/-- Squared chordal distance on `P^1(ℝ)` between `[p.1 : p.2]` and `[q.1 : q.2]`. -/
noncomputable def chordSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 * q.2 - q.1 * p.2) ^ 2 / ((p.1 ^ 2 + p.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2))

/-- The integral of the question: mean of the squared chordal distance from `[f(x) : g(x)]` to `[x : 1]`. -/
noncomputable def meanSqDisplacement (f g : ℝ[X]) : ℝ :=
  ∫ x : ℝ, chordSq (f.eval x, g.eval x) (x, 1) * (1 / (Real.pi * (1 + x ^ 2)))

/-- The complex polynomial `g - i f`. -/
noncomputable def Q (f g : ℝ[X]) : ℂ[X] :=
  g.map Complex.ofRealHom - C Complex.I * f.map Complex.ofRealHom

theorem main : ∀ f g : ℝ[X], IsCoprime f g → (Q f g).Separable →
    meanSqDisplacement f g = 1 / 2 +
      (∑ a ∈ (Q f g).roots.toFinset.filter (fun a : ℂ => a.im < 0),
        2 * (g.map Complex.ofRealHom).eval a /
          ((derivative (Q f g)).eval a * (a - Complex.I) ^ 2)).im ∧
    ((∀ a ∈ (Q f g).roots, 0 < a.im) → meanSqDisplacement f g = 1 / 2) := by sorry

end OMA.S_mo_239649_c2
