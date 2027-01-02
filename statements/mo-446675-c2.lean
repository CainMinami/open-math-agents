-- corrects: mo-446675
import Mathlib

namespace OMA.S_mo_446675_c2
open MeasureTheory
open scoped ContDiff
noncomputable section
abbrev E := Fin 3 → ℝ
abbrev Torus := Fin 3 → UnitAddCircle
abbrev H := Lp ℝ 2 (volume : Measure Torus)
def Smooth := {f : E → ℝ // ContDiff ℝ ∞ f ∧
  ∀ x : E, ∀ k : Fin 3 → ℤ, f (x + fun i => (k i : ℝ)) = f x}

def jets (u : Smooth) (n : ℕ) : C(E, E [×n]→L[ℝ] ℝ) :=
  ⟨iteratedFDeriv ℝ n u.val, (contDiff_infty.mp u.property.1 n).continuous_iteratedFDeriv le_rfl⟩

instance : TopologicalSpace Smooth := TopologicalSpace.induced jets inferInstance
instance : MeasurableSpace Smooth := borel Smooth
instance : BorelSpace Smooth := ⟨rfl⟩

/-! Only the restriction to smooth periodic functions is used. Any linear
functional on this subspace extends algebraically to the ambient vector space. -/
abbrev Test := (E → ℝ) →ₗ[ℝ] ℝ
def conv (w : Smooth) (T : Test) (x : E) := T (fun y => w.val (x - y))
def lap (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin 3, deriv (deriv (fun t : ℝ => f (x + t • Pi.single i 1))) 0
def exponent (w : Smooth) (T : Test) : ℝ :=
  (∫ x in Set.Icc (0 : E) 1, conv w T x * lap (conv w T) x) / 2
def Law (w : Smooth) (μ : Measure Smooth) : Prop :=
  ∀ T : Test, Continuous (fun u : Smooth => T u.val) →
    (∫ u : Smooth, Complex.exp ((T u.val : ℂ) * Complex.I) ∂μ) =
      (Real.exp (exponent w T) : ℂ)

def regular (f : H) := ∃ g : Torus → ℝ, Continuous g ∧ g =ᵐ[volume] f

/-! For each observable use a fixed nonlinear cosine response
on an open patch. Its Gaussian average has a jump, ruling out even continuity. -/
theorem main : ∀ (w : Smooth) (μ : Measure Smooth) [IsProbabilityMeasure μ]
    (hμ : Law w μ) (T : Test) (hc : Continuous (fun u : Smooth => T u.val))
    (U V : Set Torus) (hu : IsOpen U) (hv : IsOpen V)
    (nu : U.Nonempty) (nv : V.Nonempty) (hd : Disjoint U V),
    let f : H := indicatorConstLp 2 hu.measurableSet (measure_lt_top volume U).ne (1 : ℝ)
    let S := fun u : Smooth => Real.cos (T u.val) • f
    Continuous S ∧ Integrable S μ ∧
    (∫ u, S u ∂μ) = Real.exp (exponent w T) • f ∧
    (exponent w T < 0 → ∃ u v, S u ≠ S v) ∧
    ¬ regular (∫ u, S u ∂μ) := by sorry
end
end OMA.S_mo_446675_c2
