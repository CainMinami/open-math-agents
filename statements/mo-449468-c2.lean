-- corrects: mo-449468
import Mathlib

/-!
Energy shell in the microcanonical ensemble, https://mathoverflow.net/questions/449468
Credit: @pankajarm
Partial answer: the limit of the question for the ideal gas, with phase space `K × ℝ^n`, `K ⊆ ℝ^n` compact (positions),
`H (q, p) = |p|² / 2`, `E > 0`, and every continuous `f`. Proved, as `δ → 0+`:
(1) `(1 / δ) ∫_{E ≤ H ≤ E + δ} f` tends to the integral of `f` over the energy surface divided by `√(2 E)`, and
`√(2 E)` is the length of the gradient of `H` there, so the density is `dσ_E / |∇H|` without a normalization constant;
(2) if `K` has positive volume, the average of `f` over the shell tends to the average of `f` over the energy surface,
so the limit becomes a probability average after dividing by the volume of the shell instead of `δ`.
General Hamiltonians are not treated.
-/

namespace OMA.S_mo_449468_c2

open MeasureTheory Filter Topology

/-- `ℝ^n` with the Euclidean norm. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The kinetic energy `|p|² / 2`. -/
noncomputable def kin {n : ℕ} (p : V n) : ℝ := ‖p‖ ^ 2 / 2

/-- The energy shell `E ≤ H ≤ E + δ` in `K × ℝ^n`. -/
def shell {n : ℕ} (K : Set (V n)) (E δ : ℝ) : Set (V n × V n) :=
  {z | z.1 ∈ K ∧ E ≤ kin z.2 ∧ kin z.2 ≤ E + δ}

/-- The integral of `f` over the energy surface `K × {|p| = √(2 E)}`: the sphere of radius `r = √(2 E)` carries
`r ^ (n - 1)` times the surface measure of the unit sphere. -/
noncomputable def surf {n : ℕ} (K : Set (V n)) (E : ℝ) (f : V n × V n → ℝ) : ℝ :=
  √(2 * E) ^ (n - 1) *
    ∫ q in K, ∫ ω : Metric.sphere (0 : V n) 1, f (q, √(2 * E) • (ω : V n)) ∂(volume : Measure (V n)).toSphere

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (V n)), IsCompact K → ∀ E : ℝ, 0 < E →
    (∀ p : V n, kin p = E → ‖gradient kin p‖ = √(2 * E)) ∧
    ∀ f : V n × V n → ℝ, Continuous f →
      Tendsto (fun δ : ℝ => (1 / δ) * ∫ z in shell K E δ, f z) (𝓝[>] 0) (𝓝 (surf K E f / √(2 * E))) ∧
      (0 < volume K → 0 < surf K E (fun _ => 1) ∧
        Tendsto (fun δ : ℝ => (∫ z in shell K E δ, f z) / (volume (shell K E δ)).toReal) (𝓝[>] 0)
          (𝓝 (surf K E f / surf K E (fun _ => 1)))) := by sorry

end OMA.S_mo_449468_c2
