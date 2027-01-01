import OMAStatements.S_mo_141191_c2

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Diameters

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def v (n : ℕ) : Plane := !₂[1, (n : ℝ)]

lemma v_ne (n : ℕ) : v n ≠ 0 := by
  intro h
  have := congrArg (fun x : Plane => x 0) h
  simp [v] at this

noncomputable def line (n : ℕ) : ℝ →ₗᵢ[ℝ] Plane where
  toLinearMap := LinearMap.toSpanSingleton ℝ Plane (‖v n‖⁻¹ • v n)
  norm_map' t := by
    change ‖t • (‖v n‖⁻¹ • v n)‖ = ‖t‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs (‖v n‖⁻¹), abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (v_ne n)), mul_one]

lemma distinct : Function.Injective (fun n => Set.range (line n)) := by
  intro m n h
  have hm : v m ∈ Set.range (line m) := by
    refine ⟨‖v m‖, ?_⟩
    change ‖v m‖ • (‖v m‖⁻¹ • v m) = _
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (v_ne m)), one_smul]
  change Set.range (line m) = Set.range (line n) at h
  rw [h] at hm
  obtain ⟨t, ht⟩ := hm
  change t • (‖v n‖⁻¹ • v n) = v m at ht
  rw [smul_smul] at ht
  generalize t * ‖v n‖⁻¹ = a at ht
  have ha := congrArg (fun x : Plane => x 0) ht
  have hb := congrArg (fun x : Plane => x 1) ht
  simp [v] at ha hb
  rw [ha, one_mul] at hb
  exact_mod_cast hb.symm

lemma width_le (A : Set Plane) (hz : 0 ∈ A)
    (hA : A ⊆ Metric.closedBall 0 1) :
    (∫ g, sSup ((fun y ↦ ⟪g, y⟫_ℝ) '' A) ∂(stdGaussian Plane)) ≤
    ∫ g, ‖g‖ ∂(stdGaussian Plane) := by
  have bound (g : Plane) : ‖g‖ ∈ upperBounds ((fun y ↦ ⟪g, y⟫_ℝ) '' A) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y‖ ≤ 1 := by simpa using hA hy
    exact (real_inner_le_norm g y).trans (mul_le_of_le_one_right (norm_nonneg _) hy')
  have mem (g : Plane) : (0 : ℝ) ∈ (fun y ↦ ⟪g, y⟫_ℝ) '' A :=
    ⟨0, hz, inner_zero_right _⟩
  refine integral_mono_of_nonneg ?_ (IsGaussian.integrable_id (μ := stdGaussian Plane)).norm ?_
  · exact Filter.Eventually.of_forall fun g => le_csSup ⟨_, bound g⟩ (mem g)
  · exact Filter.Eventually.of_forall fun g => csSup_le ⟨_, mem g⟩ (bound g)

end Diameters

open Diameters

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191_c2.main) := by
  intro h
  let D := ∫ g, ‖g‖ ∂(stdGaussian ℝ)
  have hd : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt ((∫ g, ‖g‖ ∂(stdGaussian Plane)) / D)
  have hk0 : 0 < k := by
    exact_mod_cast lt_of_le_of_lt (div_nonneg (integral_nonneg fun _ => norm_nonneg _) hd) hk
  let S : Fin k → ℝ →ₗᵢ[ℝ] Plane := fun i => line i.val
  let K := Metric.closedBall (0 : Plane) 1
  have hi : Function.Injective (fun i => Set.range (S i)) :=
    fun _ _ e => Fin.ext (distinct e)
  have hz : (0 : Plane) ∈ interior K :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)
  have hs : ∀ x ∈ K, -x ∈ K := by simp [K]
  have hh := h Plane ℝ K k S (by simp) hk0 hi (isCompact_closedBall _ _)
    (convex_closedBall _ _) hz hs
  have hp (i : Fin k) : S i ⁻¹' K = Metric.closedBall (0 : ℝ) 1 := by
    ext x
    simp [K]
  have hv : 0 < (volume (Metric.closedBall (0 : ℝ) 1)).toReal := by
    rw [Real.volume_closedBall]
    norm_num
  have hzA : (0 : Plane) ∈ K ∩ ⋃ i, Set.range (S i) :=
    ⟨interior_subset hz, Set.mem_iUnion.mpr ⟨⟨0, hk0⟩, 0, map_zero _⟩⟩
  apply hk.not_ge
  refine le_trans ?_ (div_le_div_of_nonneg_right (width_le _ hzA Set.inter_subset_left) hd)
  simpa [hp, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_right₀ _ hv.ne', D] using hh
