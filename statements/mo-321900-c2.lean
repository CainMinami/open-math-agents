-- corrects: mo-321900
import Mathlib

/-!
# Self-dual integral transforms
https://mathoverflow.net/questions/321900

A mixed Parseval characterization on group manifolds. Only the topological
group and Haar measure are needed, so smoothness is immaterial. Fix the
kernel formula in advance, with s the parameter whose sign can change.
A constant family gives literal self-inversion. A phase parameter includes
the two Fourier signs, and the parameter can also represent time.

Work on any invariant space of continuous square-integrable test functions
with pointwise convergent Lebesgue integrals. The product integrability
condition permits Fubini after transforming f, as for Fourier on Schwartz
functions. It does not require the product of two bare kernels to be
integrable. The criterion uses only single transforms on independent
inputs, with the opposite kernel transposed. No symmetry or unitarity
is assumed.
-/
namespace OMA.S_mo_321900_c2

open MeasureTheory
open scoped ComplexConjugate

noncomputable def transform {G : Type} [MeasurableSpace G] (μ : Measure G)
    (K : ℝ → G → G → ℂ) (s : ℝ) (f : G → ℂ) (x : G) : ℂ :=
  ∫ y, K s x y * f y ∂μ

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
    (D : Submodule ℂ (G → ℂ)) (K : ℝ → G → G → ℂ) (t : ℝ),
    (∀ f ∈ D, Continuous f) →
    (∀ f ∈ D, ∀ g ∈ D, Integrable (fun x => f x * conj (g x)) μ) →
    (∀ s ∈ ({t, -t} : Set ℝ), ∀ f ∈ D, ∀ x, Integrable (fun y => K s x y * f y) μ) →
    (∀ s ∈ ({t, -t} : Set ℝ), ∀ f ∈ D, transform μ K s f ∈ D) →
    (∀ s ∈ ({t, -t} : Set ℝ), ∀ f ∈ D, ∀ g ∈ D,
      Integrable (fun p : G × G => K (-s) p.1 p.2 * transform μ K s f p.2 *
        conj (g p.1)) (μ.prod μ)) →
    ((∀ f ∈ D, transform μ K (-t) (transform μ K t f) = f ∧
               transform μ K t (transform μ K (-t) f) = f) ↔
     ∀ s ∈ ({t, -t} : Set ℝ), ∀ f ∈ D, ∀ g ∈ D,
       (∫ y, transform μ K s f y * (∫ x, K (-s) x y * conj (g x) ∂μ) ∂μ) =
       ∫ x, f x * conj (g x) ∂μ) := by sorry

end OMA.S_mo_321900_c2
