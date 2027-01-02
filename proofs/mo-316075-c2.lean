import OMAStatements.S_mo_316075_c2
import Mathlib

namespace P316075
open MeasureTheory ENNReal OMA.S_mo_316075_c2

private lemma mono {p : ℝ≥0∞} {Θ Θ' : Set Circle} (h : Θ ⊆ Θ') (hd : Diff p Θ') : Diff p Θ := by
  intro f hf
  filter_upwards [hd f hf] with x hx ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  exact ⟨δ, hδ, fun u hu => H u (h hu)⟩

private lemma union {p : ℝ≥0∞} {Θ Θ' : Set Circle} (h : Diff p Θ) (h' : Diff p Θ') :
    Diff p (Θ ∪ Θ') := by
  intro f hf
  filter_upwards [h f hf, h' f hf] with x hx hx' ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  obtain ⟨δ', hδ', H'⟩ := hx' ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun u hu a b ha ha' hb hb' => ?_⟩
  rcases hu with hu | hu
  · exact H u hu a b ha (ha'.trans (min_le_left _ _)) hb (hb'.trans (min_le_left _ _))
  · exact H' u hu a b ha (ha'.trans (min_le_right _ _)) hb (hb'.trans (min_le_right _ _))

private lemma rect_pre (v u : Circle) (x : ℂ) (a b : ℝ) :
    (rotation v) ⁻¹' (rect (v * x) (v * u) a b) = rect x u a b := by
  ext z
  have hv : (v : ℂ) * (starRingEnd ℂ) v = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  have e : ((v : ℂ) * z - v * x) * (starRingEnd ℂ) ((v * u : Circle) : ℂ)
      = (z - x) * (starRingEnd ℂ) u := by
    rw [Circle.coe_mul, map_mul]
    linear_combination ((z - x) * (starRingEnd ℂ) u) * hv
  simp only [rect, Set.mem_preimage, Set.mem_ofPred_eq, rotation_apply, e]

private lemma rot {p : ℝ≥0∞} {Θ : Set Circle} (v : Circle) (h : Diff p Θ) :
    Diff p ((fun u => v * u) '' Θ) := by
  intro f hf
  have hm : MeasurePreserving (rotation v) volume volume := (rotation v).measurePreserving
  have he : MeasurableEmbedding (rotation v) :=
    (rotation v).toHomeomorph.measurableEmbedding
  have h1 := h (f ∘ rotation v) (hf.comp_measurePreserving hm)
  have hm' : MeasurePreserving (rotation v).symm volume volume := (rotation v).symm.measurePreserving
  have h2 := hm'.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ a b ha ha' hb hb'
  have H1 := H u hu a b ha ha' hb hb'
  have hx0 : (v : ℂ) * (rotation v).symm x = x := by
    rw [← rotation_apply]; exact (rotation v).apply_symm_apply x
  have hr : (rotation v) ⁻¹' (rect x (v * u) a b) = rect ((rotation v).symm x) u a b := by
    rw [← rect_pre v u, hx0]
  have e : (⨍ z in rect ((rotation v).symm x) u a b, (f ∘ rotation v) z)
      = ⨍ z in rect x (v * u) a b, f z := by
    rw [setAverage_eq, setAverage_eq, ← hr]
    congr 1
    · rw [measureReal_def, measureReal_def, hm.measure_preimage_emb he]
    · exact hm.setIntegral_preimage_emb he f _
  rw [e] at H1
  simpa using H1

end P316075

theorem OMA.solution : type_of% @OMA.S_mo_316075_c2.main := by
  open OMA.S_mo_316075_c2 P316075 in
  intro p
  have hmax : Diff p {1} → ∀ v : Circle, Diff p {v} := by
    intro h v
    have := rot v h
    simpa using this
  refine ⟨fun _ _ => mono, fun _ _ => union, ?_, ?_⟩
  · intro Θ v
    refine ⟨fun h => ?_, rot v⟩
    have := rot v⁻¹ h
    rw [Set.image_image] at this
    simpa using this
  · intro h1
    have hM : ∀ Θ : Set Circle, Maximal (Diff p) Θ ↔ Θ = Set.univ ∧ Diff p Set.univ := by
      intro Θ
      constructor
      · intro hΘ
        have e : Θ = Set.univ := by
          refine Set.eq_univ_of_forall fun v => ?_
          exact hΘ.2 (union hΘ.1 (hmax h1 v)) Set.subset_union_left (Or.inr rfl)
        exact ⟨e, e ▸ hΘ.1⟩
      · rintro ⟨rfl, h⟩
        exact ⟨h, fun _ _ _ => Set.subset_univ _⟩
    refine ⟨?_, hM, ?_⟩
    · intro Θ hΘ
      induction Θ, hΘ using Set.Finite.induction_on with
      | empty => exact mono (Set.empty_subset {1}) h1
      | insert _ _ ih => rw [Set.insert_eq]; exact union (hmax h1 _) ih
    · rintro hn ⟨Θ, hΘ⟩
      exact hn ((hM Θ).1 hΘ).2
