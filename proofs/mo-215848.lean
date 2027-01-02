import OMAStatements.S_mo_215848
import Mathlib

namespace W261b
open MeasureTheory OMA.S_mo_215848

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def v : Fin 4 → E2 := ![!₂[3, 0], !₂[0, 6], !₂[-3, 0], !₂[0, -6]]
def u : Fin 4 → ℝ := ![-4, 8, -4, 8]
noncomputable def V (i : Fin 4) : E3 := lift (v i) (u i)

noncomputable def M (h : ℝ) (i : Fin 4) : E2 →ₗ[ℝ] E3 :=
  (PiLp.projₗ 2 _ 0).smulRight (V i - lift 0 h) +
    (PiLp.projₗ 2 _ 1).smulRight (V (finRotate 4 i) - lift 0 h)

noncomputable def Δ : Set E2 := convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

lemma tri (h : ℝ) (i : Fin 4) : convexHull ℝ {lift 0 h, V i, V (finRotate 4 i)} =
    (fun s => M h i s + lift 0 h) '' Δ := by
  show _ = ((M h i).toAffineMap + AffineMap.const ℝ E2 (lift 0 h)) '' Δ
  rw [Δ, AffineMap.image_convexHull]
  simp [Set.image_insert_eq, M]

lemma meas (h : ℝ) (i : Fin 4) (S : Set E2) : μHE[2] ((fun s => M h i s + lift 0 h) '' S) =
    ENNReal.ofReal √(45 * h ^ 2 + 144 * h + 1476) * volume S := by
  have e : (M h i).normDet = √(45 * h ^ 2 + 144 * h + 1476) := by
    rw [← Real.sqrt_sq (M h i).normDet_nonneg]
    congr 1
    refine ((M h i).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)).trans ?_
    rw [Matrix.det_fin_two]
    fin_cases i <;> simp [Matrix.gram, M, V, v, u, lift, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  rw [← Set.image_image (· + lift 0 h),
    (isometry_add_right _).euclideanHausdorffMeasure_image, ← e]
  simpa using (M h i).euclideanHausdorffMeasure_image_eq_normDet_mul_volume S

lemma null (k : Fin 2) : volume {s : E2 | s k = 0} = 0 :=
  Measure.addHaar_submodule volume (LinearMap.ker (PiLp.projₗ 2 _ k : E2 →ₗ[ℝ] ℝ)) fun h => by
    simpa using LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) (EuclideanSpace.single k 1)

lemma pos {s : E2} (hs : s ∈ Δ) (k : Fin 2) : 0 ≤ s k :=
  convexHull_min (t := {s : E2 | 0 ≤ s k}) (by fin_cases k <;> simp [Set.insert_subset_iff])
    (convex_halfSpace_ge (PiLp.projₗ 2 _ k : E2 →ₗ[ℝ] ℝ).isLinear 0) hs

lemma area (h : ℝ) : fanArea 4 v u 0 h =
    ∑ _i : Fin 4, ENNReal.ofReal √(45 * h ^ 2 + 144 * h + 1476) * volume Δ := by
  show μHE[2] (⋃ i, convexHull ℝ {lift 0 h, V i, V (finRotate 4 i)}) = _
  rw [measure_iUnion₀, tsum_fintype]
  · simp_rw [tri, meas]
  · intro i j hij
    refine measure_mono_null (t := (fun s => M h i s + lift 0 h) '' ({s | s 0 = 0} ∪ {s | s 1 = 0})) ?_ ?_
    · simp only [tri]
      rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
      refine ⟨s, ?_, rfl⟩
      have e0 := congr($e 0)
      have e1 := congr($e 1)
      have := pos hs 0
      have := pos hs 1
      have := pos ht 0
      have := pos ht 1
      fin_cases i <;> fin_cases j <;> simp [M, V, v, u, lift] at e0 e1 hij ⊢ <;> grind
    · rw [meas, measure_union_null (null 0) (null 1), mul_zero]
  · exact fun i => ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet

lemma at0 : ∑ i, dist (lift 0 0) (V i) = 30 := by
  simp [Fin.sum_univ_four, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, V, v, u, lift]
  norm_num

lemma med (q : E3) : 30 ≤ ∑ i, dist q (V i) := by
  have H i : inner ℝ (V i - q) (V i) ≤ dist q (V i) * ‖V i‖ := by
    rw [dist_eq_norm']
    exact real_inner_le_norm _ _
  have := H 0
  have := H 1
  have := H 2
  have := H 3
  simp [Fin.sum_univ_four, EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_three, V, v, u, lift] at *
  norm_num at *
  linarith

lemma notmed : ¬ IsGeometricMedian V (lift 0 (-8/5)) := by
  intro hm
  have H := (hm (lift 0 0)).trans_eq at0
  simp [Fin.sum_univ_four, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, V, v, u, lift] at H
  norm_num at H
  linarith [Real.lt_sqrt_of_sq_lt (show (19 : ℝ) ^ 2 < 369 by norm_num),
    Real.lt_sqrt_of_sq_lt (show (113/2 : ℝ) ^ 2 < 3204 by norm_num)]

end W261b

open W261b OMA.S_mo_215848 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro H
  refine notmed (H 4 v u 0 (by norm_num) ?_ ?_ ?_ ⟨0, fun q => at0.trans_le (med q)⟩ (-8/5) fun h => ?_)
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [orient, v, finRotate_apply] <;> norm_num
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, one_pos, fun p hp => ?_⟩
    rw [mem_ball_zero_iff] at hp
    obtain ⟨a0, a1⟩ := abs_le.1 ((PiLp.norm_apply_le p 0).trans hp.le)
    obtain ⟨b0, b1⟩ := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp.le)
    refine mem_convexHull_of_exists_fintype
      ![1/4 + p 0/6, 1/4 + p 1/12, 1/4 - p 0/6, 1/4 - p 1/12] v
      (fun i => ?_) ?_ Set.mem_range_self ?_
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
      ring
    · ext k
      fin_cases k <;> simp [Fin.sum_univ_four, v] <;> ring
  · rw [coplanar_iff_finrank_le_two]
    refine (affineIndependent_iff_not_finrank_vectorSpan_le ℝ _ rfl).1 ?_
    rw [affineIndependent_iff_of_fintype]
    intro w hw h
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
    have e0 := congr($h 0)
    have e1 := congr($h 1)
    have e2 := congr($h 2)
    simp [Fin.sum_univ_four, lift, v, u] at hw e0 e1 e2
    intro i
    fin_cases i <;> simp <;> linarith
  · simp only [area]
    gcongr ∑ _i, ENNReal.ofReal √?_ * _
    nlinarith [sq_nonneg (h + 8/5)]
