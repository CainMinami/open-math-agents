import OMAStatements.S_mo_485417_c2
import Mathlib

namespace P485417
open Set Pointwise OMA.S_mo_485417_c2
open scoped RealInnerProductSpace NNReal

/-- nearest-point projection with its variational characterization -/
lemma exists_proj {K : Set E3} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) :
    ∃ p : E3 → E3, (∀ u, p u ∈ K) ∧ ∀ u, ∀ w ∈ K, ⟪u - p u, w - p u⟫ ≤ 0 := by
  choose p hp hp' using exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hc
  exact ⟨p, hp, fun u => (norm_eq_iInf_iff_real_inner_le_zero hc (hp u)).1 (hp' u)⟩

lemma proj_lip {K : Set E3} {p : E3 → E3} (hp : ∀ u, p u ∈ K)
    (h : ∀ u, ∀ w ∈ K, ⟪u - p u, w - p u⟫ ≤ 0) (u v : E3) : ‖p u - p v‖ ≤ ‖u - v‖ := by
  have h1 := h u (p v) (hp v)
  have h2 := h v (p u) (hp u)
  have key : ‖p u - p v‖ ^ 2 ≤ ⟪u - v, p u - p v⟫ := by
    have e : ⟪u - v, p u - p v⟫ - ⟪p u - p v, p u - p v⟫ =
        -⟪u - p u, p v - p u⟫ - ⟪v - p v, p u - p v⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [← real_inner_self_eq_norm_sq]; linarith
  have h3 := real_inner_le_norm (u - v) (p u - p v)
  by_contra hlt
  push Not at hlt
  have h0 := norm_nonneg (u - v)
  nlinarith

lemma proj_fix {K : Set E3} {p : E3 → E3} (h : ∀ u, ∀ w ∈ K, ⟪u - p u, w - p u⟫ ≤ 0) {u : E3}
    (hu : u ∈ K) : p u = u := by
  have := h u u hu
  rw [real_inner_self_eq_norm_sq] at this
  have h0 : ‖u - p u‖ = 0 := by nlinarith [norm_nonneg (u - p u)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- a small push from an interior point stays in the set -/
lemma push_mem {K : Set E3} {z : E3} (hz : z ∈ interior K) (a : E3) : ∃ t : ℝ, 0 < t ∧ z + t • a ∈ K := by
  have hc : Filter.Tendsto (fun t : ℝ => z + t • a) (nhdsWithin 0 (Ioi 0)) (nhds z) := by
    have : Continuous fun t : ℝ => z + t • a := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hz)).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

lemma proj_frontier {K : Set E3} (hK : IsClosed K) {p : E3 → E3} (hp : ∀ u, p u ∈ K)
    (h : ∀ u, ∀ w ∈ K, ⟪u - p u, w - p u⟫ ≤ 0) {u : E3} (hu : u ∉ interior K) : p u ∈ frontier K := by
  rw [hK.frontier_eq]
  refine ⟨hp u, fun hi => ?_⟩
  obtain ⟨t, ht, hm⟩ := push_mem hi (u - p u)
  have := h u _ hm
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  have h0 : ‖u - p u‖ = 0 := by
    have : ‖u - p u‖ ^ 2 ≤ 0 := by
      by_contra hlt; push Not at hlt; nlinarith [mul_pos ht hlt]
    nlinarith [norm_nonneg (u - p u)]
  have e := sub_eq_zero.1 (norm_eq_zero.1 h0)
  exact hu (e ▸ hi)

lemma intr_le {S T : Set E3} {f : E3 → E3} {C : ℝ≥0} (hf : LipschitzWith C f) (hC : C ≠ 0) (hm : MapsTo f S T) (x y : E3) :
    intrinsicDist T (f x) (f y) ≤ C * intrinsicDist S x y := by
  unfold intrinsicDist
  rw [ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.coe_ne_top]
  refine le_iInf fun ⟨γ, h1, h2, h3, h4⟩ => ?_
  refine (iInf_le _ ⟨f ∘ γ, hf.continuous.comp_continuousOn h1, hm.comp h2, by simp [h3], by simp [h4]⟩).trans ?_
  exact (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ _ _)

lemma exists_net {K : Set E3} (hK : IsCompact K) (h0 : (0 : E3) ∈ interior K) {ε : ℝ}
    (hε : 0 < ε) : ∃ F : Set E3, F.Finite ∧ F ⊆ frontier K ∧ K ⊆ (1 + ε) • convexHull ℝ F := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have h1ε : 0 < 1 + ε := by linarith
  have hcf : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨F, hFs, hFf, hcov⟩ := hcf.finite_cover_balls (e := r * ε / (1 + ε)) (by positivity)
  refine ⟨F, hFf, hFs, fun x hx => ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ h1ε.ne']
  by_contra hnot
  obtain ⟨φ, c, hφ1, hφ2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ F)
    (hFf.isCompact_convexHull ℝ).isClosed hnot
  obtain ⟨a, ha⟩ : ∃ a : E3, ∀ v, φ v = ⟪a, v⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E3).symm φ, fun v => by simp⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ φ.continuous.continuousOn
  have hmax' : ∀ w ∈ K, φ w ≤ φ z := fun w hw => hmax hw
  have hxz := hmax' x hx
  have ha0 : a ≠ 0 := by
    rintro rfl
    by_cases hne : F.Nonempty
    · obtain ⟨q, hq⟩ := hne
      have := hφ1 q (subset_convexHull ℝ F hq)
      rw [ha] at this hφ2
      simp at this hφ2; linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      have : frontier K = ∅ := by simpa using hcov
      rcases (frontier_eq_empty_iff (s := K)).1 this with h | h
      · rw [h] at hx; exact hx
      · exact (noncompact_univ E3) (h ▸ hK)
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hzf : z ∈ frontier K := by
    rw [hK.isClosed.frontier_eq]
    refine ⟨hz, fun hi => ?_⟩
    obtain ⟨t, ht, hm⟩ := push_mem hi a
    have := hmax' _ hm
    rw [map_add, map_smul, ha a, real_inner_self_eq_norm_sq, smul_eq_mul] at this
    have : 0 < t * ‖a‖ ^ 2 := by positivity
    linarith
  have hM : r * ‖a‖ ≤ φ z := by
    have := hmax' ((r / ‖a‖) • a) (hball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_of_eq (by field_simp)))
    rw [map_smul, ha a, real_inner_self_eq_norm_sq, smul_eq_mul] at this
    calc _ = r / ‖a‖ * ‖a‖ ^ 2 := by field_simp
      _ ≤ _ := this
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hcov hzf)
  have h1 := hφ1 q (subset_convexHull ℝ F hq)
  rw [map_smul, smul_eq_mul] at hφ2
  have h2 : φ z - φ q ≤ ‖a‖ * (r * ε / (1 + ε)) := by
    rw [← map_sub, ha]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hapos.le)
    rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hzq).le
  have h3 : (1 + ε)⁻¹ * φ x ≤ (1 + ε)⁻¹ * φ z := mul_le_mul_of_nonneg_left hxz (by positivity)
  have h4 : ‖a‖ * (r * ε / (1 + ε)) ≤ φ z * (ε / (1 + ε)) := by
    calc _ = (r * ‖a‖) * (ε / (1 + ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
  have h5 : φ z * (ε / (1 + ε)) + (1 + ε)⁻¹ * φ z = φ z := by field_simp; ring
  linarith

end P485417

open P485417 Set Pointwise OMA.S_mo_485417_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_485417_c2.main := by
  intro K hK hc h0 ε hε
  obtain ⟨F, hFf, hFs, hsub⟩ := exists_net hK h0 hε
  have h1ε : 0 < 1 + ε := by linarith
  set P := convexHull ℝ F with hP
  have hPK : P ⊆ K := convexHull_min (hFs.trans hK.isClosed.frontier_subset) hc
  have hPc : IsCompact P := hFf.isCompact_convexHull ℝ
  have hint : interior K ⊆ (1 + ε) • interior P := by
    rw [← interior_smul₀ h1ε.ne']; exact interior_mono hsub
  have h0P : (0 : E3) ∈ interior P := by
    have := hint h0
    rwa [mem_smul_set_iff_inv_smul_mem₀ h1ε.ne', smul_zero] at this
  obtain ⟨p, hp, hp'⟩ := exists_proj hPc (convex_convexHull ℝ F) ⟨0, interior_subset h0P⟩
  obtain ⟨q, hq, hq'⟩ := exists_proj hK hc ⟨0, interior_subset h0⟩
  have hf : MapsTo p (frontier K) (frontier P) := fun x hx =>
    proj_frontier hPc.isClosed hp hp' fun hi => hx.2 (interior_mono hPK hi)
  have hg : MapsTo (fun x => q ((1 + ε) • x)) (frontier P) (frontier K) := fun x hx => by
    refine proj_frontier hK.isClosed hq hq' fun hi => hx.2 ?_
    have := hint hi
    rwa [smul_mem_smul_set_iff₀ h1ε.ne'] at this
  refine ⟨F, hFf, hFs, h0P, hPK, hsub, p, fun x => q ((1 + ε) • x), hf, hg, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxK := hK.isClosed.frontier_subset hx
    have hy : (1 + ε)⁻¹ • x ∈ P := (mem_smul_set_iff_inv_smul_mem₀ h1ε.ne' _ _).1 (hsub hxK)
    have h1 := hp' x _ hy
    have h2 : ‖p x - x‖ ≤ ‖(1 + ε)⁻¹ • x - x‖ := by
      have e : (1 + ε)⁻¹ • x - x = ((1 + ε)⁻¹ • x - p x) - (x - p x) := by abel
      rw [norm_sub_rev, e]
      have h3 := norm_sub_sq_real ((1 + ε)⁻¹ • x - p x) (x - p x)
      rw [real_inner_comm] at h3
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      nlinarith [sq_nonneg ‖(1 + ε)⁻¹ • x - p x‖]
    refine h2.trans ?_
    have e : (1 + ε)⁻¹ • x - x = (-(ε / (1 + ε))) • x := by
      have h4 : -(ε / (1 + ε)) = (1 + ε)⁻¹ - 1 := by field_simp; ring
      rw [h4, sub_smul, one_smul]
    rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_self hε.le (by linarith)) (norm_nonneg _)
  · intro x hx
    have hxK := hPK (hPc.isClosed.frontier_subset hx)
    have h1 := proj_lip hq hq' ((1 + ε) • x) x
    rw [proj_fix hq' hxK] at h1
    refine h1.trans (le_of_eq ?_)
    have e : (1 + ε) • x - x = ε • x := by rw [add_smul, one_smul]; abel
    rw [e, norm_smul, Real.norm_of_nonneg hε.le]
  · intro x _ y _
    have hl : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun u v => by
      simpa [dist_eq_norm] using proj_lip hp hp' u v
    simpa using intr_le hl one_ne_zero hf x y
  · intro x _ y _
    have hl : LipschitzWith (1 + ε).toNNReal (fun x => q ((1 + ε) • x)) := LipschitzWith.of_dist_le_mul fun u v => by
      have := proj_lip hq hq' ((1 + ε) • u) ((1 + ε) • v)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg h1ε.le] at this
      simpa [dist_eq_norm, Real.coe_toNNReal _ h1ε.le] using this
    exact intr_le hl (by simpa using h1ε) hg x y
