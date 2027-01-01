-- corrects: mo-473444
import Mathlib

/-!
MathOverflow 473444. We use the compact carrier closure D for uniform convergence.
The measure counts only D, even when its boundary has positive area.
Membership in the relative Bergman closure is tested in the ambient L² metric
on a class with a holomorphic representative. The test uses only monomial moments.
-/
namespace OMA.S_mo_473444_c2
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable (D : Set ℂ)

def area : Measure (closure D) :=
  (volume.restrict D).comap (Subtype.val : closure D → ℂ)

def mon (n : ℕ) : C(closure D, ℂ) :=
  ⟨fun z => (z.val)^n, by fun_prop⟩

def entire : Submodule ℂ C(closure D, ℂ) where
  carrier := {u | ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : closure D, u z = f z}
  zero_mem' := ⟨fun _ => 0, differentiable_const _, fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_, hf.add hg, fun z => congrArg₂ (· + ·) (hu z) (hv z)⟩
  smul_mem' := by
    rintro a u ⟨f,hf,hu⟩
    exact ⟨_, hf.const_smul a, fun z => congrArg (a • ·) (hu z)⟩

theorem main : ∀ (D : Set ℂ), IsOpen D → ∀ h : IsCompact (closure D),
    letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp h
    letI : IsFiniteMeasure (area D) := by
      constructor
      exact lt_of_le_of_lt (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet)
        (lt_of_le_of_lt (Measure.restrict_apply_le D _)
          (lt_of_le_of_lt (measure_mono (t := closure D) (Set.image_subset_iff.mpr fun (x : closure D) _ => x.property))
            h.measure_lt_top))
    let T : C(closure D, ℂ) →L[ℂ] Lp ℂ 2 (area D) := ContinuousMap.toLp 2 (area D) ℂ
    ∀ F : Lp ℂ 2 (area D),
      (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ ∀ᵐ z ∂area D, F z = f z) →
      (F ∈ closure (T '' (entire D : Set C(closure D, ℂ))) ↔
        ∀ g : Lp ℂ 2 (area D), (∀ n : ℕ, ⟪g, T (mon D n)⟫_ℂ = 0) →
          ⟪g, F⟫_ℂ = 0) := by sorry

end
end OMA.S_mo_473444_c2
