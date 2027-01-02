-- corrects: mo-490216
import Mathlib

/-!
# First-exit expectations for interpolated lattice walks and Brownian motion

Source: https://mathoverflow.net/questions/490216
Credit: @vince-gonzalez
-/

namespace OMA.S_mo_490216_c2

open MeasureTheory Filter Topology
open scoped Classical

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Steps (d : ℕ) := ℕ → Fin d × Bool

def axis {d : ℕ} (i : Fin d) : Point d :=
  fun j => if j = i then 1 else 0

def walkLaw {d : ℕ} (μ : Measure (Steps d)) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin d × Bool),
    μ {ω | ∀ i : Fin n, ω i.val = w i} = ((2 * (d : ENNReal)) ^ n)⁻¹

noncomputable def segmentPath {d : ℕ} (x : Point d) (ε : ℝ)
    (ω : Steps d) (t : ℝ) : Point d :=
  let step : ℕ → Point d := fun k =>
    (if (ω k).2 then ε else -ε) • axis (ω k).1
  let n := ⌊t⌋₊
  x + (∑ k ∈ Finset.range n, step k) + (t - (n : ℝ)) • step n

/-- Continuous paths from zero with the joint characteristic functions of standard
Brownian motion. Time is restricted to the nonnegative half-line. -/
def brownianLaw {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → Point d) : Prop :=
  (∀ ω, B ω 0 = 0 ∧ ContinuousOn (B ω) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (fun ω => B ω t)) ∧
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → ∀ a : Fin n → Point d,
    (∫ ω, Complex.exp (Complex.I *
      ((∑ i : Fin n, ∑ k : Fin d, a i k * B ω (t i) k : ℝ) : ℂ)) ∂P) =
    (Real.exp (-(∑ i : Fin n, ∑ j : Fin n,
      min (t i) (t j) * (∑ k : Fin d, a i k * a j k)) / 2) : ℂ)

def regularBoundary {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (R : Set (Point d))
    (P : Measure Ω) (B : Ω → ℝ → Point d) : Prop :=
  ∀ z ∈ frontier R, ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
    ∃ t ∈ Set.Ioo 0 δ, z + B ω t ∉ R

noncomputable def payoff {d : ℕ} (R : Set (Point d)) (f : Point d → ℝ)
    (γ : ℝ → Point d) : ℝ :=
  let A := {t : ℝ | 0 ≤ t ∧ γ t ∉ R}
  if A.Nonempty then f (γ (sInf A)) else 0

theorem main : ∀ (d : ℕ), 0 < d →
    ∀ (R : Set (Point d)), IsOpen R → Bornology.IsBounded R →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (B : Ω → ℝ → Point d), brownianLaw P B → regularBoundary R P B →
    ∀ (f : Point d → ℝ), ContinuousOn f (frontier R) →
    ∀ (μ : Measure (Steps d)), IsProbabilityMeasure μ → walkLaw μ →
    ∀ x ∈ R,
      let W := fun (ε : ℝ) (ω : Steps d) => payoff R f (segmentPath x ε ω)
      let H := fun ω => payoff R f (fun t => x + B ω t)
      (∀ ε : ℝ, 0 < ε → Integrable (W ε) μ) ∧ Integrable H P ∧
      Tendsto (fun ε => ∫ ω, W ε ω ∂μ) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂P)) := by
  sorry

end OMA.S_mo_490216_c2
