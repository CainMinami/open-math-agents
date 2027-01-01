-- corrects: mo-226453
import Mathlib

/-!
A boundary representation criterion for https://mathoverflow.net/questions/226453.

On the compact metric interval finite Borel measures are regular. We integrate
against a complex measure using its density with respect to the sum of the
total variations of its two signed components, which dominates both.

The harmonic extension of the circle character of frequency -n restricts
on the real diameter to x ↦ x^|n|, including at both endpoints. Thus the
criterion asks for an L² density of the measure swept onto the boundary,
tested against all trigonometric polynomials with normalized Haar measure.
-/
namespace OMA.S_mo_226453_c2

open MeasureTheory AddCircle

abbrev I := Set.Icc (-1 : ℝ) 1

noncomputable def control (μ : ComplexMeasure I) : Measure I :=
  μ.re.totalVariation + μ.im.totalVariation

noncomputable def integrate (μ : ComplexMeasure I) (p : I → ℂ) : ℂ :=
  ∫ x, p x * μ.rnDeriv (control μ) x ∂(control μ)

noncomputable abbrev Boundary := Lp ℂ 2 (haarAddCircle (T := 1))

def Represents (μ : ComplexMeasure I) (g : Boundary) : Prop :=
  ∀ (s : Finset ℤ) (a : ℤ → ℂ),
    integrate μ (fun x => ∑ n ∈ s, a n * (x.val : ℂ) ^ n.natAbs) =
      ∫ t : AddCircle 1, (∑ n ∈ s, a n * fourier (-n) t) * g t ∂haarAddCircle

theorem main : ∀ μ : ComplexMeasure I,
    Summable (fun k : ℕ => ‖integrate μ (fun x => (x.val : ℂ) ^ k)‖ ^ 2) ↔
      ∃! g : Boundary, Represents μ g := by sorry

end OMA.S_mo_226453_c2
