-- corrects: mo-153004
import Mathlib

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace OMA.S_mo_153004_c2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Fundamental solution of minus the Laplacian, with the logarithmic
normalization in dimension two. -/
noncomputable def fundamental (x z : V) : ℝ :=
  let d := Module.finrank ℝ V
  if d = 2 then -(2 * Real.pi)⁻¹ * Real.log ‖z - x‖
  else (‖z - x‖ ^ ((2 : ℤ) - d)) /
    (((d : ℝ) - 2) * d * (volume (Metric.ball (0 : V) 1)).toReal)

/-- Local defining functions are negative inside and normalized at the
base point so their gradients are the outward unit normals. -/
def SmoothDomain (E : Set V) (n : V → V) : Prop :=
  IsOpen E ∧ IsConnected E ∧ ∀ y ∈ frontier E, ‖n y‖ = 1 ∧
    ∃ ρ : V → ℝ, ContDiffAt ℝ ∞ ρ y ∧ ρ y = 0 ∧
      (∀ v, fderiv ℝ ρ y v = inner ℝ (n y) v) ∧
      ∀ᶠ z in 𝓝 y, z ∈ E ↔ ρ z < 0

def Correction (E : Set V) (Φ : V → V → ℝ) : Prop :=
  ∀ x ∈ E, HarmonicOnNhd (Φ x) E ∧ ContinuousOn (Φ x) (closure E) ∧
    ∀ y ∈ frontier E, Φ x y = fundamental x y

/-- The inward one-sided derivative equals the negative outer derivative. -/
noncomputable def poisson (Φ : V → V → ℝ) (n : V → V) (y x : V) : ℝ :=
  derivWithin (fun t : ℝ => fundamental x (y - t • n y) - Φ x (y - t • n y))
    (Ici 0) 0

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    2 ≤ Module.finrank ℝ V → ∀ (E : Set V) (n : V → V) (Φ : V → V → ℝ),
    SmoothDomain E n → Correction E Φ →
    ∀ y ∈ frontier E, IntegrableOn (poisson Φ n y) E := by sorry

end OMA.S_mo_153004_c2
