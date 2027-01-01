import OMAStatements.S_mo_154486_c2
import Mathlib

namespace UniqErg
open MeasureTheory Filter Topology

/-- Averages of point masses along an orbit. -/
noncomputable def avg {Y : Type} [MeasurableSpace Y] (g : Y → Y) (y : Y) (n : ℕ) : Measure Y :=
  ((n + 1 : ℕ) : ENNReal)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (g^[k] y)

lemma avg_prob {Y : Type} [MeasurableSpace Y] (g : Y → Y) (y : Y) (n : ℕ) : IsProbabilityMeasure (avg g y n) := by
  constructor
  rw [avg, Measure.smul_apply, Measure.finset_sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma avg_int {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (g : Y → Y) (y : Y) (n : ℕ)
    (h : BoundedContinuousFunction Y ℝ) :
    ∫ z, h z ∂(avg g y n) = ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), h (g^[k] y) := by
  rw [avg, integral_smul_measure, integral_finset_sum_measure]
  · simp only [integral_dirac, smul_eq_mul]
    congr 1
    simp [ENNReal.toReal_inv]
    norm_cast
  · intro i _
    exact h.integrable _

/-- Krylov-Bogolyubov: a continuous self-map of a compact metric space has an invariant probability. -/
lemma exists_inv {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : Y → Y) (hg : Continuous g) (y : Y) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ MeasurePreserving g ν ν := by
  let m : ℕ → ProbabilityMeasure Y := fun n => ⟨avg g y n, avg_prob g y n⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map m) (by simp)
  have hν' : Tendsto m U (𝓝 ν) := hν
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hν'
  refine ⟨ν, inferInstance, hg.measurable, ?_⟩
  have : IsProbabilityMeasure ((ν : Measure Y).map g) := Measure.isProbabilityMeasure_map hg.measurable.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
  rw [integral_map hg.measurable.aemeasurable h.continuous.measurable.aestronglyMeasurable]
  have h1 := hν' h
  have h2 := hν' (h.compContinuous ⟨g, hg⟩)
  have h3 : Tendsto (fun n : ℕ => ∫ z, (h.compContinuous ⟨g, hg⟩) z ∂(m n : Measure Y) - ∫ z, h z ∂(m n : Measure Y))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => 2 * ‖h‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖h‖)
    refine squeeze_zero_norm (fun n => ?_) h4
    have e1 : ∫ z, (h.compContinuous ⟨g, hg⟩) z ∂(m n : Measure Y) = _ := avg_int g y n _
    have e2 : ∫ z, h z ∂(m n : Measure Y) = _ := avg_int g y n h
    rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
    have e3 : ∑ k ∈ Finset.range (n + 1), ((h.compContinuous ⟨g, hg⟩) (g^[k] y) - h (g^[k] y))
        = h (g^[n+1] y) - h (g^[0] y) := by
      rw [← Finset.sum_range_sub (fun k => h (g^[k] y))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply']; rfl
    rw [e3, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n + 1), one_div, mul_comm]
    gcongr
    calc _ ≤ ‖h (g^[n+1] y)‖ + ‖h (g^[0] y)‖ := norm_sub_le _ _
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
      _ = _ := by ring
  exact sub_eq_zero.mp (tendsto_nhds_unique (h2.sub h1) (h3.mono_left hU))

lemma exists_inv_on {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (D : Set X)
    (hD : IsCompact D) (hf : Set.MapsTo f D D) (x : X) (hx : x ∈ D) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving f ν ν ∧ ν Dᶜ = 0 := by
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hc : Continuous (hf.restrict f D D) := f.continuous.restrict hf
  obtain ⟨ν, h1, h2⟩ := exists_inv _ hc ⟨x, hx⟩
  have hm : Measurable (Subtype.val : D → X) := measurable_subtype_coe
  refine ⟨ν.map Subtype.val, Measure.isProbabilityMeasure_map hm.aemeasurable, ⟨f.continuous.measurable, ?_⟩, ?_⟩
  · rw [Measure.map_map f.continuous.measurable hm]
    have : f ∘ (Subtype.val : D → X) = Subtype.val ∘ (hf.restrict f D D) := rfl
    rw [this, ← Measure.map_map hm hc.measurable, h2.map_eq]
  · rw [Measure.map_apply hm hD.isClosed.isOpen_compl.measurableSet]
    convert measure_empty (μ := ν)
    ext z; simp

end UniqErg

open UniqErg MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_154486_c2.main := by
  intro X _ _ _ f K hK hfK μ hμ huniq hsupp
  have hmaps : Set.MapsTo f K K := fun x hx => hfK ▸ Set.mem_image_of_mem f hx
  have hit : ∀ n : ℕ, ∀ x ∈ K, f^[n] x ∈ K := fun n x hx => hmaps.iterate n hx
  have dense : ∀ x ∈ K, closure (Set.range fun n : ℕ => f^[n] x) = K := by
    intro x hx
    have hsub : closure (Set.range fun n : ℕ => f^[n] x) ⊆ K :=
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact hit n x hx) hK.isClosed
    refine le_antisymm hsub ?_
    have hm : Set.MapsTo f (closure (Set.range fun n : ℕ => f^[n] x)) (closure (Set.range fun n : ℕ => f^[n] x)) := by
      refine Set.MapsTo.closure ?_ f.continuous
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩
    obtain ⟨ν, h1, h2, h3⟩ := exists_inv_on f _ (hK.of_isClosed_subset isClosed_closure hsub) hm x
      (subset_closure ⟨0, rfl⟩)
    have h4 := huniq ν ⟨h1, h2, measure_mono_null (Set.compl_subset_compl.mpr hsub) h3⟩
    rw [h4] at h3
    intro z hz
    by_contra hn
    exact (hsupp _ isClosed_closure.isOpen_compl ⟨z, hn, hz⟩).ne' h3
  refine ⟨dense, ?_⟩
  by_cases hper : ∃ x ∈ K, x ∈ Function.periodicPts f
  · left
    obtain ⟨x, hx, n, hn, hp⟩ := hper
    refine ⟨x, hx, n, hn, hp, ?_⟩
    have e : (Set.range fun n : ℕ => f^[n] x) = {y | ∃ k < n, f^[k] x = y} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k % n, Nat.mod_lt _ hn, hp.iterate_mod_apply k⟩
      · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
    have hfin : {y | ∃ k < n, f^[k] x = y}.Finite := by
      have := (Set.finite_Iio n).image (fun k => f^[k] x)
      exact this
    rw [← dense x hx, e, hfin.isClosed.closure_eq]
  · right
    push_neg at hper
    refine ⟨⟨hK.isClosed, fun x hx => ?_⟩, hper⟩
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    have h1 : x ∈ closure (Set.range fun n : ℕ => f^[n] (f x)) := by rw [dense _ (hmaps hx)]; exact hx
    refine closure_mono ?_ h1
    rintro _ ⟨n, rfl⟩
    refine ⟨hit n _ (hmaps hx), fun h => hper x hx ⟨n + 1, Nat.succ_pos n, ?_⟩⟩
    exact h
