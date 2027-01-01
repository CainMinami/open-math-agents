import OMAStatements.S_mo_380342_c2
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped NNReal ENNReal
open OMA.S_mo_380342_c2

namespace BoundaryLayer

variable {n : ℕ}

private lemma slab (n : ℕ) :
    ∃ a : ℝ≥0, ∀ (B : Set (Fin n → ℝ)) (t : ℝ), 0 ≤ t →
      μH[(↑(n+1) : ℝ)] (B ×ˢ Icc (-t) t) =
        (a : ℝ≥0∞) * μH[(n : ℝ)] B * ENNReal.ofReal t := by
  have hd : Module.finrank ℝ (Model n) = n + 1 := by
    simp [Model, Module.finrank_prod]
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (μH[(↑(n+1) : ℝ)] : Measure (Model n)) =
      b • (volume.prod volume) := by
    rw [← hd]
    exact ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have hv : (μH[(n : ℝ)] : Measure (Fin n → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin n))
  refine ⟨b * 2, fun B t ht => ?_⟩
  rw [hb, Measure.smul_apply, prod_prod, Real.volume_Icc, hv, show t - -t = 2 * t by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.smul_def]
  simp only [smul_eq_mul]
  ac_rfl

private lemma chart_bound (e : Space n ≃ Model n) {K L : ℝ≥0}
    (he : LipschitzWith K e) (hi : LipschitzWith L e.symm) (F : Set (Space n)) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r →
      μH[(↑(n+1) : ℝ)] (e.symm '' (((fun x => (e x).1) '' F) ×ˢ Icc (-(K*r)) (K*r))) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] F := by
  obtain ⟨a, ha⟩ := slab n
  have hp : LipschitzWith K (fun x => (e x).1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := he.dist_le_mul x y
    rw [Prod.dist_eq] at h
    exact (max_le_iff.mp h).1
  refine ⟨L ^ (↑(n+1) : ℝ) * a * K ^ (n : ℝ) * K, fun r hr => ?_⟩
  refine (hi.hausdorffMeasure_image_le (by positivity) _).trans ?_
  rw [ha _ _ (by positivity), ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h := hp.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity) F
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right h _) _) _).trans ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (Nat.cast_nonneg _)]
  exact le_of_eq (by ac_rfl)

private def Bound (F S : Set (Space n)) : Prop :=
  ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    μH[(↑(n+1) : ℝ)] (thickening r S) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] F

private lemma local_bound {Ω : Set (Space n)} (hc : HasLipschitzCharts Ω)
    (p : Space n) (hp : p ∈ frontier Ω) :
    ∃ S ∈ nhdsWithin p (frontier Ω), Bound (frontier Ω) S := by
  obtain ⟨e, K, L, U, he, hi, ho, hu, hU⟩ := hc p hp
  let P := fun x => e.symm ((e x).1, 0)
  have hP : Continuous P := hi.continuous.comp (he.continuous.fst.prodMk continuous_const)
  have hfix : P p = p := by
    unfold P
    rw [← (hU p hu).1.mp hp, Prod.mk.eta, e.symm_apply_apply]
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp (ho.inter (ho.preimage hP)) p
    ⟨hu, show P p ∈ U by rwa [hfix]⟩
  have hd2 : 0 < d / 2 := half_pos hd
  obtain ⟨C, hC⟩ := chart_bound e he hi (frontier Ω)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds p hd2), C, d / 2, hd2, ?_⟩
  intro r hr hrd
  refine (measure_mono ?_).trans (hC r hr)
  intro x hx
  obtain ⟨y, ⟨hy, hyp⟩, hxy⟩ := mem_thickening_iff.mp hx
  change dist y p < d / 2 at hyp
  have hxU := hdU (show x ∈ ball p d from (dist_triangle x y p).trans_lt (by linarith))
  have hyU := hdU (show y ∈ ball p d from hyp.trans (by linarith))
  have hfront : P x ∈ frontier Ω := (hU _ hxU.2).1.mpr (by simp [P])
  refine ⟨e x, ⟨⟨P x, hfront, by simp [P]⟩, ?_⟩, e.symm_apply_apply _⟩
  have h := (he.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg)
  rw [Prod.dist_eq, max_le_iff, (hU y hyU.1).1.mp hy, Real.dist_eq, sub_zero] at h
  exact abs_le.mp h.2

private lemma global_bound {Ω : Set (Space n)} (hb : Bornology.IsBounded Ω)
    (hc : HasLipschitzCharts Ω) : Bound (frontier Ω) (frontier Ω) := by
  have hcompact : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine hcompact.induction_on (p := Bound (frontier Ω)) ?_ ?_ ?_ (local_bound hc)
  · exact ⟨0, 1, one_pos, fun r _ _ => by simp⟩
  · rintro S T hST ⟨C, d, hd, h⟩
    exact ⟨C, d, hd, fun r hr hrd =>
      (measure_mono (thickening_subset_of_subset r hST)).trans (h r hr hrd)⟩
  · rintro S T ⟨C, d, hd, h⟩ ⟨D, b, hb', h'⟩
    refine ⟨C + D, min d b, lt_min hd hb', fun r hr hrm => ?_⟩
    rw [thickening_union, ENNReal.coe_add, add_mul, add_mul]
    exact (measure_union_le _ _).trans
      (add_le_add (h r hr (lt_min_iff.mp hrm).1) (h' r hr (lt_min_iff.mp hrm).2))

end BoundaryLayer

theorem OMA.solution : type_of% @OMA.S_mo_380342_c2.main := by
  intro n Ω _ _ hb hc
  obtain ⟨C, d, hd, h⟩ := BoundaryLayer.global_bound hb hc
  refine ⟨max C 1, le_max_right _ _, d, hd, fun r hr hrd => ?_⟩
  refine (measure_mono inter_subset_right).trans ((h r hr hrd).trans ?_)
  gcongr
  exact le_max_left _ _
