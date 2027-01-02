-- corrects: mo-310500
import Mathlib

/-!
# Continuous-time semigroup domination for bundle heat kernels (Kato / Hess-Schrader-Uhlenbrock)

Source: https://mathoverflow.net/questions/310500
Credit: @Kay0k1, @yhay81

On a Hermitian vector bundle with connection Laplacian, the bundle heat semigroup `e^{t L_twist}`
is pointwise dominated in norm by the scalar heat semigroup `e^{t L_scal}` (Kato / Hess-Schrader-Uhlenbrock).
On a finite graph `Fin n` with nonnegative off-diagonal weights `W i j ≥ 0`, isometric parallel
transports `U i j : E →ₗᵢ[ℝ] E`, and diagonal potential/degree `d : Fin n → ℝ`, the twisted
and scalar generators are
  `(L_twist v) i = ∑ j, W i j • U i j (v j) - d i • v i`,
  `(L_scal f) i  = ∑ j, W i j * f j - d i * f i`.

This corrected edition upgrades `mo-310500` (which only stated discrete-time iterates
`(twist W U)^[k]`, an immediate induction on the triangle inequality) to the genuine
continuous-time heat semigroups `NormedSpace.exp (t • L_twist)` and `NormedSpace.exp (t • L_scal)`
for all `t ≥ 0`, stating both positivity of the scalar heat semigroup and pointwise norm
domination `‖exp(t • L_twist) v i‖ ≤ exp(t • L_scal) (fun j => ‖v j‖) i`.

Not covered:
- Continuous-space heat kernels on noncompact Riemannian manifolds.
-/

namespace OMA.S_mo_310500_c2

/-- The twisted connection Laplacian on sections of a metric bundle over `Fin n`. -/
noncomputable def twistLaplacian {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E)) (d : Fin n → ℝ) :
    (Fin n → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi fun i =>
    (∑ j : Fin n,
      (W i j) • (U i j).toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) j)) -
    (d i) • ContinuousLinearMap.proj (R := ℝ) i

/-- The scalar Laplacian with the same weights `W` and diagonal `d`. -/
noncomputable def scalLaplacian {n : ℕ} (W : Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (∑ j : Fin n, (W i j) • ContinuousLinearMap.proj (R := ℝ) j) -
    (d i) • ContinuousLinearMap.proj (R := ℝ) i

/-- Continuous-time semigroup positivity and Kato / Hess-Schrader-Uhlenbrock domination
for all `t ≥ 0`. -/
theorem main : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E))
    (d : Fin n → ℝ),
    (∀ i j, 0 ≤ W i j) →
    (∀ (t : ℝ), 0 ≤ t → ∀ (f : Fin n → ℝ), (∀ i, 0 ≤ f i) →
      ∀ i, 0 ≤ NormedSpace.exp (t • scalLaplacian W d) f i) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (v : Fin n → E) (i : Fin n),
      ‖NormedSpace.exp (t • twistLaplacian W U d) v i‖ ≤
        NormedSpace.exp (t • scalLaplacian W d) (fun j => ‖v j‖) i) := by
  sorry

end OMA.S_mo_310500_c2
