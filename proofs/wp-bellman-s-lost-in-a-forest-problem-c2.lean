import OMAStatements.S_wp_bellman_s_lost_in_a_forest_problem_c2
import Mathlib

open OMA.S_wp_bellman_s_lost_in_a_forest_problem_c2 Set

namespace V4_bellman

theorem lower (γ : ℝ → Plane) (hesc : IsEscapePath γ) : 2 ≤ eVariationOn γ (Icc 0 1) := by
  by_contra hlt
  push Not at hlt
  set L := eVariationOn γ (Icc 0 1)
  have hLt : L ≠ ⊤ := ne_top_of_lt hlt
  have key : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ 0) (γ t) + dist (γ t) (γ 1) ≤ L.toReal := by
    intro t ht
    have h1 : edist (γ 0) (γ t) ≤ eVariationOn γ (Icc 0 t) :=
      eVariationOn.edist_le γ ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have h2 : edist (γ t) (γ 1) ≤ eVariationOn γ (Icc t 1) :=
      eVariationOn.edist_le γ ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩
    have h3 := eVariationOn.Icc_add_Icc γ (s := univ) ht.1 ht.2 (mem_univ t)
    simp only [univ_inter] at h3
    have h4 : edist (γ 0) (γ t) + edist (γ t) (γ 1) ≤ L := (add_le_add h1 h2).trans h3.le
    rw [dist_edist, dist_edist, ← ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _)]
    exact ENNReal.toReal_mono hLt h4
  have hL2 : L.toReal < 2 := by
    have := ENNReal.toReal_strict_mono (by simp) hlt
    simpa using this
  set m := midpoint ℝ (γ 0) (γ 1)
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - m‖ < 1 := by
    intro t ht
    have hk := key t ht
    have e : γ t - m = (1 / 2 : ℝ) • ((γ t - γ 0) + (γ t - γ 1)) := by
      simp only [m, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [e, norm_smul]
    have := norm_add_le (γ t - γ 0) (γ t - γ 1)
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (γ 0)] at hk
    norm_num
    linarith
  obtain ⟨t, ht, hs⟩ := hesc (IsometryEquiv.subRight m) (by
    simp only [IsometryEquiv.subRight_apply, Metric.mem_closedBall, dist_zero_right]
    exact (hmid 0 ⟨le_rfl, zero_le_one⟩).le)
  simp only [IsometryEquiv.subRight_apply, mem_sphere_zero_iff_norm] at hs
  exact absurd hs (hmid t ht).ne

noncomputable def e : Plane := EuclideanSpace.single 0 1

theorem ne1 : ‖e‖ = 1 := by simp [e]

noncomputable def seg (t : ℝ) : Plane := (2 * t - 1) • e

theorem seg_dist (x y : ℝ) : dist (seg x) (seg y) = 2 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, seg, seg, ← sub_smul, norm_smul, ne1, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rw [show 2 * x - 1 - (2 * y - 1) = 2 * (x - y) by ring, abs_mul]
  norm_num

theorem seg_cont : Continuous seg := by
  unfold seg; fun_prop

theorem seg_esc : IsEscapePath seg := by
  intro φ h0
  have hc : ContinuousOn (fun t => ‖φ (seg t)‖) (Icc 0 1) :=
    (continuous_norm.comp (φ.continuous.comp seg_cont)).continuousOn
  have h0' : ‖φ (seg 0)‖ ≤ 1 := by simpa using h0
  have h1 : 1 ≤ ‖φ (seg 1)‖ := by
    have hd : dist (φ (seg 1)) (φ (seg 0)) = 2 := by
      rw [φ.dist_eq, seg_dist]; norm_num
    have := norm_sub_le (φ (seg 1)) (φ (seg 0))
    rw [← dist_eq_norm, hd] at this
    linarith
  obtain ⟨t, ht, hv⟩ := intermediate_value_Icc zero_le_one hc ⟨h0', h1⟩
  exact ⟨t, ht, by simpa using hv⟩

theorem seg_len : eVariationOn seg (Icc 0 1) = 2 := by
  apply le_antisymm
  · have hl : LipschitzWith 2 seg := LipschitzWith.of_dist_le_mul fun x y => by
      rw [seg_dist]; norm_num
    have := (hl.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1)
      (mapsTo_univ _ _)
    simp only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at this
    simpa using this
  · have := eVariationOn.edist_le seg (s := Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [edist_dist, seg_dist] at this
    simpa using this

end V4_bellman

theorem OMA.solution : type_of% @OMA.S_wp_bellman_s_lost_in_a_forest_problem_c2.main :=
  ⟨⟨V4_bellman.seg, V4_bellman.seg_cont, V4_bellman.seg_esc, V4_bellman.seg_len⟩, V4_bellman.lower⟩
