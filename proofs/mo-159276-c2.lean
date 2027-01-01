import OMAStatements.S_mo_159276_c2

open scoped ContDiff
open Topology Metric OMA.S_mo_159276_c2

theorem OMA.solution : type_of% @OMA.S_mo_159276_c2.main := by
  intro c hc he hclosed hspeed hcurv hdisj hescape
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have ht : ContDiff ℝ ∞ (tangent c) :=
    (hc.comp contDiff_fst).add (contDiff_snd.smul (hd.comp contDiff_fst))
  have hinj : Function.Injective (tangent c) := by
    rintro ⟨s,a⟩ ⟨r,b⟩ hab
    have hsr : s = r := by
      by_contra h
      exact hdisj s r h a b hab
    subst r
    have hv : deriv c s ≠ 0 := hspeed s
    have : a = b := smul_left_injective ℝ hv (add_left_cancel
      (show c s + a • deriv c s = c s + b • deriv c s from hab))
    subst b
    rfl
  have hproper : IsProperMap (tangent c) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨ht.continuous, ?_⟩
    intro K hK
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
    obtain ⟨B, hB⟩ := hescape (R + 1)
    have hbound : Continuous (fun s => (R + ‖c s‖) / ‖deriv c s‖) :=
      (continuous_const.add he.continuous.norm).div hd.continuous.norm
        (fun s => norm_ne_zero_iff.mpr (hspeed s))
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℝ) B).exists_bound_of_continuousOn
      hbound.continuousOn
    refine (isCompact_closedBall (0 : ℝ × ℝ) (max B D)).of_isClosed_subset
      (hK.isClosed.preimage ht.continuous) ?_
    rintro ⟨s,a⟩ hp
    have hy : ‖c s + a • deriv c s‖ ≤ R := hR (tangent c (s,a)) hp
    have hs : ‖s‖ ≤ B := by
      by_contra! h
      exact (not_lt_of_ge ((hB s h.le a).trans hy)) (lt_add_one R)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le_max hs ?_
    have hb := hD s (by rwa [mem_closedBall, dist_zero_right])
    refine le_trans ?_ ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb))
    apply (le_div_iff₀ (norm_pos_iff.mpr (hspeed s))).mpr
    rw [← norm_smul]
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (c s + a • deriv c s) (c s)).trans (add_le_add_left hy _)
  have emb := IsClosedEmbedding.of_continuous_injective_isClosedMap
    ht.continuous hinj hproper.isClosedMap
  let U := tangent c ⁻¹' (Set.range c)ᶜ
  refine ⟨U, tangent c, hclosed.isOpen_compl.preimage ht.continuous, ?_,
    emb.isEmbedding.comp IsEmbedding.subtypeVal, ht.contDiffOn, ?_⟩
  · ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,hp⟩
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,hp,rfl⟩
  rintro ⟨s,t⟩ hp
  have ht0 : t ≠ 0 := by
    intro h
    apply hp
    exact ⟨s, by simp [tangent, h]⟩
  have hf := ((contDiff_infty_iff_deriv.mp hc).1 s).hasDerivAt.hasFDerivAt
  have hg := ((contDiff_infty_iff_deriv.mp hd).1 s).hasDerivAt.hasFDerivAt
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (s,t) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,t) :=
    hasFDerivAt_snd
  have hder := (hf.comp (s,t) hfst).add (hsnd.smul (hg.comp (s,t) hfst))
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ hab
  rw [show fderiv ℝ (tangent c) (s,t) = _ from hder.fderiv] at hab
  change a • deriv c s + (t • (a • deriv (deriv c) s) + b • deriv c s) = 0 at hab
  rw [smul_smul, add_comm ((t*a) • _), ← add_assoc, ← add_smul] at hab
  obtain ⟨hsum, hprod⟩ := hcurv s _ _ hab
  have ha := (mul_eq_zero.mp hprod).resolve_left ht0
  subst a
  simp at hsum
  subst b
  rfl
