-- corrects: mo-302546
import Mathlib

/-!
MathOverflow 302546. We take the classical divergence theorem of Bogovskii
given in the question as a premise. For scalar data, the rows of A are the
constant covectors a^i. Full row rank suffices. The same multiplier K works
on every domain, hence preserves uniformity under translations and dilations.
We use equivalent finite-dimensional sup and operator norms.
-/

namespace OMA.S_mo_302546_c2

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

abbrev X (d : ℕ) := Fin d → ℝ

variable {d m : ℕ}

/-- The graph of the gradient on W₀¹ᵖ, defined by closure of smooth test fields. -/
def ZeroTrace (Ω : Set (X d)) (p : ℝ≥0∞) (u : X d → X m)
    (G : X d → X d →L[ℝ] X m) : Prop :=
  let μ := volume.restrict Ω
  MemLp u p μ ∧ MemLp G p μ ∧
  ∃ v : ℕ → X d → X m,
    (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fderiv ℝ (v n) - G) p μ) atTop (𝓝 0)

/-- Solvability of ∑ᵢ aⁱ ∂ᵢu = f with gradient bound C. -/
def Solves (A : X m →L[ℝ] X d) (Ω : Set (X d)) (p C : ℝ≥0∞) : Prop :=
  ∀ f : X d → ℝ, MemLp f p (volume.restrict Ω) → (∫ x in Ω, f x) = 0 →
    ∃ (u : X d → X m) (G : X d → X d →L[ℝ] X m), ZeroTrace Ω p u G ∧
      (∀ᵐ x ∂volume.restrict Ω, (∑ i : Fin d, A (G x (Pi.single i 1)) i) = f x) ∧
      eLpNorm G p (volume.restrict Ω) ≤ C * eLpNorm f p (volume.restrict Ω)

theorem main : ∀ (d m : ℕ), 1 < d → ∀ A : X m →L[ℝ] X d, Function.Surjective A →
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
      ∀ (Ω : Set (X d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ p C : ℝ≥0∞, 1 < p → p < ⊤ → 0 < C → C < ⊤ →
      Solves (ContinuousLinearMap.id ℝ (X d)) Ω p C → Solves A Ω p (K * C) := by
  sorry

end OMA.S_mo_302546_c2
