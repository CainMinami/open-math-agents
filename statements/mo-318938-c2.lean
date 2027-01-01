-- corrects: mo-318938
import Mathlib

/-!
For Haar probability on a compact group the dual is discrete. We describe a
positive Radon measure by its masses on a complete set of inequivalent
continuous complex irreducibles. Continuity in finite dimension is tested
against linear functionals on the endomorphism space.

We characterize the masses by inversion at the identity on central
trigonometric polynomials. The inner integral is the unnormalized trace
of the Fourier transform. This test space avoids any pointwise convergence
assumption on arbitrary continuous functions. The result applies in particular
to compact projective quaternion unit groups at ramified places.
-/

namespace OMA.S_mo_318938_c2

def CoeffContinuous {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ L : Module.Dual ℂ (Module.End ℂ V), Continuous (fun g => L (ρ g))

theorem main :
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (dg : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure dg]
      [MeasureTheory.IsProbabilityMeasure dg]
      {ι : Type} (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]
      (π : ∀ i, Representation ℂ G (V i)) [∀ i, (π i).IsIrreducible],
      (∀ i, CoeffContinuous (π i)) →
      (∀ i j, Nonempty (Representation.Equiv (π i) (π j)) → i = j) →
      (∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (σ : Representation ℂ G W) [σ.IsIrreducible], CoeffContinuous σ →
          ∃ i, Nonempty (Representation.Equiv σ (π i))) →
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      ((∀ f ∈ Submodule.span ℂ (Set.range fun i => (π i).character),
        HasSum (fun i => (w i : ℂ) *
          (∫ g, (π i).character g⁻¹ * f g ∂dg)) (f 1)) ↔
        ∀ i, w i = (Module.finrank ℂ (V i) : ℝ)) ∧
      ((∀ i, w i = (Module.finrank ℂ (V i) : ℝ)) →
        ∀ i, w i = (Module.finrank ℂ (V i) : ℝ)⁻¹ ↔ Module.finrank ℂ (V i) = 1) := by
  sorry

end OMA.S_mo_318938_c2
