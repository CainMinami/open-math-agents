-- corrects: mo-300842
import Mathlib

namespace OMA.S_mo_300842_c2

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def boxLaw (a : ℕ → ℝ) (I : Finset ℕ) : Measure (I → ℝ) :=
  volume.restrict (Set.univ.pi fun i : I => Set.Icc (a i) (a i + 1))

noncomputable def weighted (a b : ℕ → ℝ) (I : Finset ℕ) : Measure (I → ℝ) :=
  (1 / 2 : ℝ≥0∞) • (boxLaw a I + boxLaw b I)

def pad (I : Finset ℕ) (x : I → ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ I then x ⟨i, h⟩ else 0

/-- A two-phase field on sequence space. The finite Lebesgue density is half
the sum of the indicators of two unit boxes. For constant shifts 0 and 2
all coordinates share the same choice of interval. The zero-padded laws
converge weakly in the product topology. https://mathoverflow.net/questions/300842 -/
theorem main : ∀ a b : ℕ → ℝ, ∃ μ : Measure (ℕ → ℝ),
    IsProbabilityMeasure μ ∧
    (∀ I : Finset ℕ, IsProbabilityMeasure (weighted a b I) ∧
      μ.map I.restrict = weighted a b I) ∧
    ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      Tendsto (fun n : ℕ => ∫ x, f (pad (Finset.range n) x) ∂weighted a b (Finset.range n))
        atTop (𝓝 (∫ x, f x ∂μ)) := by sorry

end OMA.S_mo_300842_c2
