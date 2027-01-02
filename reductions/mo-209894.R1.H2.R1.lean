import OMAReductions.R_mo_209894_R1
import Mathlib

-- Reduction mo-209894.R1.H2.R1 of step mo-209894.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_mo_209894_R1_H2_R1

open MeasureTheory Set OMA.S_mo_209894

-- Source: https://mathoverflow.net/questions/209894
-- Grzegorek's theorem, as quoted in Theorem 2(1) of
-- https://shelah.logic.at/files/181438/732.pdf is the motivation for H1.

/-- A non-null set admits an injection into a universally null set.
This is a separate classical set-theoretic input. -/
def H1 : Prop :=
  ∃ S U : Set ℝ, volume S ≠ 0 ∧ Nonempty (S ↪ U) ∧
    ∀ μ : Measure ℝ, μ univ = 1 → (∀ r : ℝ, μ {r} = 0) → μ U = 0

/-- The open extraction problem in the strict cardinal regime.
No measurable space beyond the usual Borel spaces occurs here. -/
def H2 : Prop :=
  Cardinal.mk ℝ ≠ Cardinal.aleph 1 →
    (∀ f : ClosedUnitInterval → ℝ, ∃ μ : Measure ℝ, μ univ = 1 ∧
      ∀ t : Set ℝ, MeasurableSet t → μ t ≤ volume (Subtype.val '' (f ⁻¹' t))) →
    (∃ S : Set ℝ, volume S ≠ 0 ∧
      ∀ N : S → Set ℝ, (∀ i, volume (N i) = 0) →
        ∃ x : ClosedUnitInterval, ∀ i, (x : ℝ) ∉ N i) →
      ∃ s : Set ℝ, ¬ s.Countable ∧
        ∀ t : Set ℝ, t ⊆ s → ¬ t.Countable → volume t ≠ 0

/-- A single arbitrary real-valued function can be made measurable by
a countably generated enlargement. Every Borel test then obeys a bound
in terms of the original outer measure, even for non-Borel inverse images. -/
lemma dominated_law
    (ext : ∀ m : MeasurableSpace ClosedUnitInterval,
      @MeasurableSpace.CountablyGenerated ClosedUnitInterval m →
        borel ClosedUnitInterval ≤ m → ExtendsLebesgue m)
    (f : ClosedUnitInterval → ℝ) :
    ∃ μ : Measure ℝ, μ univ = 1 ∧
      ∀ t : Set ℝ, MeasurableSet t → μ t ≤ volume (Subtype.val '' (f ⁻¹' t)) := by
  have hb : (inferInstance : MeasurableSpace ClosedUnitInterval) = borel ClosedUnitInterval :=
    BorelSpace.measurable_eq
  have hsub : @Measurable ClosedUnitInterval ℝ (borel ClosedUnitInterval) _ Subtype.val := by
    rw [← hb]
    exact measurable_subtype_coe
  let m := borel ClosedUnitInterval ⊔ MeasurableSpace.comap f (inferInstance : MeasurableSpace ℝ)
  have hg : @MeasurableSpace.CountablyGenerated ClosedUnitInterval (borel ClosedUnitInterval) := by
    rw [← hb]
    infer_instance
  obtain ⟨ν,hν⟩ := ext m (hg.sup (MeasurableSpace.CountablyGenerated.comap f)) le_sup_left
  have hf : @Measurable ClosedUnitInterval ℝ m _ f := measurable_iff_comap_le.mpr le_sup_right
  have hall : ν univ = 1 := by
    rw [hν _ MeasurableSet.univ]
    rw [Set.image_univ, Subtype.range_val]
    change volume (Icc (0:ℝ) 1) = 1
    simp [Real.volume_Icc]
  have htest (s : Set ClosedUnitInterval) : ν s ≤ volume (Subtype.val '' s) := by
    let T := toMeasurable volume (Subtype.val '' s)
    have ht : MeasurableSet T := measurableSet_toMeasurable _ _
    have hpre : @MeasurableSet ClosedUnitInterval (borel ClosedUnitInterval)
        (Subtype.val ⁻¹' T) := by
      exact ht.preimage hsub
    calc
      _ ≤ ν (Subtype.val ⁻¹' T) := measure_mono (fun x hx =>
        subset_toMeasurable volume (Subtype.val '' s) (mem_image_of_mem _ hx))
      _ = volume (Subtype.val '' (Subtype.val ⁻¹' T : Set ClosedUnitInterval)) := hν _ hpre
      _ ≤ volume T := measure_mono (image_preimage_subset _ _)
      _ = _ := measure_toMeasurable _
  refine ⟨ν.map f, ?_, ?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, hall]
  · intro t ht
    rw [Measure.map_apply hf ht]
    exact htest _

/-- There cannot be a cover by null sets indexed by any set injecting
into a universally null set. The labels are chosen with no regularity. -/
lemma avoid_cover
    (law : ∀ f : ClosedUnitInterval → ℝ, ∃ μ : Measure ℝ, μ univ = 1 ∧
      ∀ t : Set ℝ, MeasurableSet t → μ t ≤ volume (Subtype.val '' (f ⁻¹' t)))
    {S U : Set ℝ} (e : S ↪ U)
    (hu : ∀ μ : Measure ℝ, μ univ = 1 → (∀ r : ℝ, μ {r} = 0) → μ U = 0)
    (N : S → Set ℝ) (hN : ∀ i, volume (N i) = 0) :
    ∃ x : ClosedUnitInterval, ∀ i, (x : ℝ) ∉ N i := by
  by_contra! h
  choose g hg using h
  let f : ClosedUnitInterval → ℝ := fun x => (e (g x)).val
  obtain ⟨μ,hm,ht⟩ := law f
  have noatom (r : ℝ) : μ {r} = 0 := by
    refine le_bot_iff.mp ((ht _ (measurableSet_singleton r)).trans ?_)
    by_cases hr : ∃ x, f x = r
    · obtain ⟨x,rfl⟩ := hr
      rw [← show volume (N (g x)) = ⊥ from hN _]
      apply measure_mono
      rintro _ ⟨y,hy,rfl⟩
      have he : g y = g x := e.injective (Subtype.ext (show f y = f x from hy))
      exact he ▸ hg y
    · have he : f ⁻¹' {r} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hr ⟨x,hx⟩
      simp [he]
  let B := toMeasurable μ U
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hz : μ B = 0 := (measure_toMeasurable U).trans (hu μ hm noatom)
  have hc : f ⁻¹' Bᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hx (subset_toMeasurable μ U (e (g x)).property)
  have ht' := ht Bᶜ hb.compl
  rw [hc, image_empty, measure_empty] at ht'
  have hsum := measure_add_measure_compl hb (μ := μ)
  rw [hm, hz, zero_add, le_bot_iff.mp ht'] at hsum
  exact zero_ne_one hsum

theorem main : H1 → H2 → OMA.R_mo_209894_R1.H2 := by
  rintro ⟨S,U,hs,⟨e⟩,hu⟩ extract hch ext
  have law := dominated_law ext
  exact extract hch law ⟨S,hs,avoid_cover law e hu⟩

end OMA.R_mo_209894_R1_H2_R1
