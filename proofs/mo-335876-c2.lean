import OMAStatements.S_mo_335876_c2

namespace OMA.P_mo_335876_c2

open OMA.S_mo_335876_c2 Filter Set Topology

private lemma right_dir_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} {L : ℝ} (hmin : IsLocalMin f x)
    (hL : hasRightDirectionalDerivative f x v L) : 0 ≤ L := by
  have hcont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x ≤ f (x + t • v) := htend.eventually hmin
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ (f (x + t • v) - f x) / t := by
    filter_upwards [hge, hpos] with t h1 h2
    exact div_nonneg (sub_nonneg.mpr h1) h2.le
  exact ge_of_tendsto hL hq

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), IsLocalMin f x →
      ∀ (v : E) (L : ℝ),
        (hasRightDirectionalDerivative f x v L → 0 ≤ L) ∧
        (hasTwoSidedDirectionalDerivative f x v L → L = 0) := by
  intro E _ _ f x hmin v L
  refine ⟨right_dir_nonneg hmin, fun hL => ?_⟩
  have h1 : 0 ≤ L := by
    apply right_dir_nonneg hmin
    exact hL.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
  have h2 : 0 ≤ -L := by
    apply right_dir_nonneg (v := -v) hmin
    have hneg_tend : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact neg_ne_zero.mpr (ne_of_gt ht)
    have hcomp := (hL.comp hneg_tend).neg
    refine hcomp.congr fun t => ?_
    simp only [Function.comp_apply, neg_smul, smul_neg, div_neg, neg_neg]
  linarith

end OMA.P_mo_335876_c2

theorem OMA.solution : type_of% @OMA.S_mo_335876_c2.main :=
  OMA.P_mo_335876_c2.main
