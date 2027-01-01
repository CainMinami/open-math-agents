-- corrects: mo-180292
import Mathlib

/-!
MathOverflow 180292, option 1. We take the three squared terms in the
weighted Sobolev norm additively, and use the equivalent sum of L² norms.

On each [b,a] away from the degeneracy, use the weak derivative identity
against C¹ tests vanishing at both ends. We parametrize such tests by
their continuous derivative q of integral zero, so the test itself is
x ↦ ∫ t in b..x, q t. This includes all interior smooth compactly supported
tests. Testing up to a with zero trace is valid since all three functions
are integrable on [b,a] by the weighted L² conditions. No value or trace
of the Sobolev function or its derivative at either endpoint is prescribed.
-/
namespace OMA.S_mo_180292_c2
open MeasureTheory Set

def WeakDeriv (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ b ∈ Ioo 0 a, IntervalIntegrable f volume b a ∧ IntervalIntegrable g volume b a ∧
    ∀ q : ℝ → ℝ, Continuous q → (∫ t in b..a, q t) = 0 →
      (∫ x in b..a, f x * q x) = -(∫ x in b..a, g x * (∫ t in b..x, q t))

def W20 (a : ℝ) (f g k : ℝ → ℝ) : Prop :=
  WeakDeriv a f g ∧ WeakDeriv a g k ∧
  MemLp f 2 (volume.restrict (Ioo 0 a)) ∧
  MemLp (fun x => x * g x) 2 (volume.restrict (Ioo 0 a)) ∧
  MemLp (fun x => x * k x) 2 (volume.restrict (Ioo 0 a))

noncomputable def wNorm (a : ℝ) (f g k : ℝ → ℝ) : ℝ :=
  let μ := volume.restrict (Ioo 0 a)
  lpNorm f 2 μ + lpNorm (fun x => x * g x) 2 μ + lpNorm (fun x => x * k x) 2 μ

theorem main : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ f g k : ℝ → ℝ, W20 a f g k →
      ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 a) ∧
        f =ᵐ[volume.restrict (Ioo 0 a)] F ∧
        ∀ x ∈ Icc 0 a, |F x| ≤ C * wNorm a f g k := by sorry

end OMA.S_mo_180292_c2
