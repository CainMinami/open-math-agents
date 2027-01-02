-- corrects: mo-463338
import Mathlib

open Set MeasureTheory unitInterval

namespace OMA.S_mo_463338_c2

noncomputable section

variable {n d : ℕ} (v : Fin n → Fin d → ℝ)

abbrev Space := Submodule.span ℝ (range v)

def gen (i : Fin n) : Space v :=
  ⟨v i, Submodule.subset_span (mem_range_self i)⟩

/-- The inherited norm is the coordinate sup norm. -/
def body : Set (Space v) :=
  Metric.closedBall 0 1 ∩
    (fun c : Fin n → ℝ => ∑ i, c i • gen v i) '' Ici 0

/-- Invert the CDF of the coded point using a uniform seed. -/
def quant (ν : Measure I) (u : I) : I :=
  sSup {x : I | ν.real (Icc 0 x) < u.val}

/-- Exact inverse transform with an intrinsic volume oracle. The code and its
measurable left inverse can be chosen independently of the sampled seed.
No complexity bound for evaluating the CDF is asserted. -/
theorem main : ∀ (n d : ℕ) (v : Fin n → Fin d → ℝ), (∀ i, ‖v i‖ = 1) →
    let K := body v
    let μ : Measure (Space v) := Measure.addHaar
    let P := (μ K)⁻¹ • μ.comap (Subtype.val : K → Space v)
    MeasurableSet K ∧ 0 < μ K ∧ μ K < ⊤ ∧ IsProbabilityMeasure P ∧
    ∃ (encode : K → I) (decode : I → K),
      Measurable encode ∧ Measurable decode ∧ Function.LeftInverse decode encode ∧
      let sample := decode ∘ quant (P.map encode)
      Measurable sample ∧ volume.map sample = P ∧
      volume.map (fun u => (sample u).val) = (μ K)⁻¹ • μ.restrict K := by
  sorry

end
end OMA.S_mo_463338_c2
