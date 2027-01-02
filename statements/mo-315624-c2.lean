-- corrects: mo-315624
import Mathlib

/-!
MathOverflow 315624 asks for an algebraic or geometric interpretation of the
Lebesgue decomposition. We use local vector spaces of finite signed increments.
The two coordinate axes are mutually singular, with the absolutely continuous
axis parametrized by L¹ modulo almost everywhere equality. Orthogonality here
means disjointness of total variations.

An extended signed measure is given in Jordan coordinates p − n, with at least
one side finite. Its two global components are specified separately on positive
and negative parts to avoid subtraction of infinities. On every measurable
piece E of finite variation the same linear coordinates recover the restrictions
of the singular part and the truncation of a single global density. The
exhaustion ensures that such pieces cover the space even for infinite measures.

https://mathoverflow.net/questions/315624
-/

namespace OMA.S_mo_315624_c2

open MeasureTheory

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ],
    ∃ (S : Submodule ℝ (SignedMeasure X))
      (D : SignedMeasure X ≃ₗ[ℝ] S × (X →₁[μ] ℝ)),
      (∀ v : SignedMeasure X, v ∈ S ↔ v ⟂ᵥ μ.toENNRealVectorMeasure) ∧
      (∀ (s : S) (g : X →₁[μ] ℝ), D.symm (s, g) = s.val + μ.withDensityᵥ g) ∧
      (∀ v : SignedMeasure X, v ≪ᵥ μ.toENNRealVectorMeasure ↔ (D v).1 = 0) ∧
      (∀ (s : S) (g : X →₁[μ] ℝ), s.val.totalVariation ⟂ₘ SignedMeasure.totalVariation (μ.withDensityᵥ g)) ∧
      ∀ (p n : Measure X) [SigmaFinite p] [SigmaFinite n],
        p ⟂ₘ n → (IsFiniteMeasure p ∨ IsFiniteMeasure n) →
        ∃ (a b : Measure X) (f : X → ℝ),
          Measurable f ∧ a ⟂ₘ b ∧ (a + b) ⟂ₘ μ ∧
          p = a + μ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
          n = b + μ.withDensity (fun x => ENNReal.ofReal (-f x)) ∧
          ((IsFiniteMeasure a ∧ IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x)))) ∨
           (IsFiniteMeasure b ∧ IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (-f x))))) ∧
          (∃ U : ℕ → Set X, Monotone U ∧ (⋃ i, U i) = Set.univ ∧
            ∀ i, MeasurableSet (U i) ∧ IsFiniteMeasure (μ.restrict (U i)) ∧
              IsFiniteMeasure (p.restrict (U i)) ∧ IsFiniteMeasure (n.restrict (U i))) ∧
          ∀ (E : Set X), MeasurableSet E →
            ∀ [IsFiniteMeasure (p.restrict E)] [IsFiniteMeasure (n.restrict E)],
            let v := (p.restrict E).toSignedMeasure - (n.restrict E).toSignedMeasure
            (D v).1.val.toJordanDecomposition.posPart = a.restrict E ∧
            (D v).1.val.toJordanDecomposition.negPart = b.restrict E ∧
            ⇑(D v).2 =ᵐ[μ] E.indicator f := by
  sorry

end OMA.S_mo_315624_c2
