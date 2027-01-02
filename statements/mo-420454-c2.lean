-- corrects: mo-420454
import Mathlib

/-!
Finding an asymptotically flat manifold with Ric_(r φ) = sin θ / r², https://mathoverflow.net/questions/420454
Credit: @pankajarm
For `f = sin θ · G(cos θ)` with `G` continuous, a continuous symmetric 2-tensor field `T` on `{r > 1} ⊂ ℝ³` with
`T(∂_r, ∂_φ) = f / r²` exists if and only if `G 1 = 0` and `G (-1) = 0`. The Ricci tensor of a `C²` metric is such a field,
so `G = 1` shows that no metric at all, asymptotically flat or not, has `Ric_(r φ) = sin θ / r²`: the answer to the first
question is no. The case `G = 1` and the definitions extend the parent statement of this problem.
This is a partial answer: the condition on `G` is necessary for a Ricci tensor but only shown sufficient for a tensor field, so
the second question (some `f` on the sphere with nonzero integral) is not settled, for example for `f = (sin θ)³`.
Ricci curvature itself is not formalized.
-/

namespace OMA.S_mo_420454_c2

/-- The Euclidean radius `r`. -/
noncomputable def radius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The coordinate vector `∂_r`. -/
noncomputable def radial (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => x i / radius x

/-- The coordinate vector `∂_φ`. -/
def azimuthal (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 1, x 0, 0]

/-- `sin θ`. -/
noncomputable def sinTheta (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / radius x

/-- `cos θ`. -/
noncomputable def cosTheta (x : Fin 3 → ℝ) : ℝ := x 2 / radius x

theorem main : ∀ G : ℝ → ℝ, Continuous G →
    ((∃ T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
        ContinuousOn T {x | 1 < radius x} ∧ (∀ x, (T x).IsSymm) ∧
        ∀ x, 1 < radius x →
          ∑ i, ∑ j, radial x i * T x i j * azimuthal x j = sinTheta x * G (cosTheta x) / radius x ^ 2) ↔
      G 1 = 0 ∧ G (-1) = 0) := by sorry

end OMA.S_mo_420454_c2
