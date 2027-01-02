import OMAStatements.S_mo_61737_c2

open OMA.S_mo_61737_c2 Set Metric Filter Topology
open scoped UpperHalfPlane

namespace CuspProof

variable {M : Type} [MetricSpace M] (S : Surface M)

lemma depth (z : ℍ) (hz : S.Y ≤ z.im) :
    infDist (S.c.proj z) S.K = Real.log z.im - Real.log S.Y := by
  let b := point z.re S.Y S.pos
  have hb : S.c.proj b ∈ S.K := (S.cuspRim b le_rfl).2 rfl
  apply le_antisymm
  · calc
      _ ≤ dist (S.c.proj z) (S.c.proj b) := infDist_le_dist_of_mem hb
      _ ≤ dist z b := S.c.short z b
      _ = _ := by
        rw [UpperHalfPlane.dist_of_re_eq (show z.re = b.re from rfl), Real.dist_eq]
        exact abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log S.pos hz))
  · apply (le_infDist ⟨_, hb⟩).2
    intro p hp
    obtain ⟨w, rfl, hw⟩ := S.c.liftMin z p
    have hY : w.im ≤ S.Y := by
      by_contra! h
      exact h.ne' ((S.cuspRim w h.le).1 hp)
    calc
      _ ≤ Real.log z.im - Real.log w.im :=
        sub_le_sub_left (Real.log_le_log w.im_pos hY) _
      _ ≤ dist (Real.log z.im) (Real.log w.im) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ dist z w := UpperHalfPlane.dist_log_im_le z w
      _ = _ := hw

lemma agrees (z : ℍ) (hz : S.Y ≤ z.im) :
    collar S z.re (1/z.im) = rho S (S.c.proj z) := by
  have ht := one_div_pos.mpr z.im_pos
  unfold collar
  rw [dif_pos ht]
  let w := point (AddCircle.equivIco 1 0 (z.re : Angle)).val (1/(1/z.im))
    (one_div_pos.mpr ht)
  have hw : w.im = z.im := one_div_one_div _
  exact congrArg (rho S) ((S.cuspFibres w z (hz.trans hw.ge) hz).2
    ⟨AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (z.re : Angle)), hw⟩)

lemma formula (θ : Angle) (t : ℝ) (ht : 0 ≤ t) (htY : t ≤ 1/S.Y) :
    collar S θ t = S.Y * t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [collar]
  let z := point (AddCircle.equivIco 1 0 θ).val (1/t) (one_div_pos.mpr h)
  have hz : S.Y ≤ z.im := by
    change S.Y ≤ 1/t
    simpa only [one_div_one_div] using one_div_le_one_div_of_le h htY
  unfold collar
  rw [dif_pos h]
  change Real.exp (-infDist (S.c.proj z) S.K) = _
  rw [depth S z hz, neg_sub, Real.exp_sub, Real.exp_log S.pos, Real.exp_log z.im_pos]
  change S.Y / (1/t) = _
  simp

lemma unique : UniqueDiffOn ℝ half := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear 0
  · refine ⟨(0, 1), mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), 0 < q.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
    exact h.mono fun _ hq => hq.le

end CuspProof

open CuspProof

theorem OMA.solution : type_of% @OMA.S_mo_61737_c2.main := by
  intro M inst S
  have heq (q : ℝ × ℝ) (hq : q ∈ half) (ht : q.2 ≤ 1/S.Y) :
      chartRho S q = normalForm S.Y q := formula S q.1 q.2 hq ht
  refine ⟨fun z hz => ⟨depth S z hz, agrees S z hz⟩, formula S,
    ⟨normalForm S.Y, (normalForm S.Y).contDiff, heq⟩, ?_⟩
  intro x
  have hp : 0 < 1/S.Y := one_div_pos.mpr S.pos
  have hx : (x, (0 : ℝ)) ∈ half := le_refl (0 : ℝ)
  have hd : HasFDerivWithinAt (chartRho S) (normalForm S.Y) half (x, 0) := by
    apply (normalForm S.Y).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq _ (heq _ hx hp.le)
    have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, 0), q.2 < 1/S.Y :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds hp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with q hq ht
    exact heq q hq ht.le
  refine ⟨by simp [chartRho, collar], hd, ?_⟩
  rw [hd.fderivWithin (CuspProof.unique _ hx)]
  intro h
  have he := DFunLike.congr_fun h (0, 1)
  exact S.pos.ne' (by simpa [normalForm] using he)

