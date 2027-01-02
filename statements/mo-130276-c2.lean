-- corrects: mo-130276
import Mathlib

/-!
# Smooth density in the evolution space on a closed time interval
https://mathoverflow.net/questions/130276

For a real Banach space V the continuous linear inclusion J into its dual
specifies how the time derivative is interpreted (e.g. via a Hilbert pivot).
We use Bochner representatives and the distributional derivative of J ∘ u.
Only the scalar probes in that definition have support inside (0,T).
The approximants are restrictions of smooth maps to the compact interval
[0,T], so their relative supports are compact and both traces are free.
-/
namespace OMA.S_mo_130276_c2

open MeasureTheory Set
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def InGraph (T : ℝ) (J : V →L[ℝ] (V →L[ℝ] ℝ)) (u : ℝ → V) (v : ℝ → (V →L[ℝ] ℝ)) : Prop :=
  MemLp u 2 (volume.restrict (Icc 0 T)) ∧ MemLp v 2 (volume.restrict (Icc 0 T)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 T →
    J (∫ t in Icc 0 T, deriv φ t • u t) = -(∫ t in Icc 0 T, φ t • v t)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (J : V →L[ℝ] (V →L[ℝ] ℝ)), Function.Injective J →
    ∀ T : ℝ, 0 < T → ∀ u v, InGraph T J u v → ∀ ε : ℝ, 0 < ε →
    ∃ f : ℝ → V, ContDiff ℝ ∞ f ∧
      HasCompactSupport (fun t : Icc (0 : ℝ) T => f t) ∧
      (∫ t in Icc 0 T, ‖f t - u t‖ ^ 2) +
      (∫ t in Icc 0 T, ‖J (deriv f t) - v t‖ ^ 2) < ε := by sorry

end OMA.S_mo_130276_c2
