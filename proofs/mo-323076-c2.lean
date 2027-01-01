import OMAStatements.S_mo_323076_c2

open OMA.S_mo_323076_c2 Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Bolza

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Data E} {x : ℝ → E} {u : ℝ → ℝ} {p : ℝ → E →L[ℝ] ℝ}

private theorem minimum (he : Differentiable ℝ D.ell)
    (opt : ∀ z w, feasible D z w → cost D x u ≤ cost D z w)
    (hp : adjoint D x u p) (hr : regular D x u p) :
    ∀ᵐ t, t ∈ Icc 0 D.T → ∀ w ∈ Icc (0 : ℝ) 1, 0 ≤ (w - u t) * phi D x p t := by
  filter_upwards [hr] with t ht ht' w hw
  obtain ⟨X,Y,q,hX,hfe,hY,hq,Yt,qt,_,acq,acp,lin⟩ := ht ht' w hw
  let J := fun ε => cost D (X ε) (needle u t w ε)
  have hmin : IsLocalMinOn J (Ici 0) 0 := by
    have hn : needle u t w 0 = u := by funext s; simp [needle]
    change ∀ᶠ ε in 𝓝[≥] (0 : ℝ), J 0 ≤ J ε
    filter_upwards [hfe] with ε hε
    simp only [J, hX, hn]
    exact opt _ _ hε
  have hd : HasDerivWithinAt J (q D.T + p D.T (Y D.T)) (Ici 0) 0 := by
    rw [hp.2.2.1]
    exact hq.add ((he (x D.T)).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hY
      (by simp [hX]))
  have cone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_mem_closure, inter_eq_self_of_subset_left Ioi_subset_Ici_self, closure_Ioi]
    simp
  have hsign : 0 ≤ q D.T + p D.T (Y D.T) := by
    simpa using hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt cone
  have hz : ∀ᵐ s, s ∈ uIcc t D.T →
      HasDerivAt (fun r => q r + p r (Y r)) 0 s := by
    rw [uIcc_of_le ht'.2]
    filter_upwards [lin, hp.2.2.2] with s hs ha hs'
    obtain ⟨dp,hdp,eq⟩ := ha ⟨ht'.1.trans hs'.1,hs'.2⟩
    obtain ⟨hy,hb⟩ := hs hs'
    have hsum := hb.add (hdp.clm_apply hy)
    rw [eq, show B D (x s) (u s) (Y s) +
        (-p s (A D (x s) (u s) (Y s)) - B D (x s) (u s) (Y s) +
          p s (A D (x s) (u s) (Y s))) = 0 by ring] at hsum
    exact hsum
  obtain ⟨C,hC⟩ := (acq.add acp).const_of_ae_hasDerivAt_zero hz
  have hh : q D.T + p D.T (Y D.T) = q t + p t (Y t) :=
    (hC _ right_mem_uIcc).trans (hC _ left_mem_uIcc).symm
  rw [hh, qt, Yt, map_smul, smul_eq_mul, ← mul_add, add_comm (D.M _)] at hsign
  exact hsign

private theorem increasing {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (ac : AbsolutelyContinuousOnInterval f 0 T)
    (pos : ∀ᵐ t, t ∈ Icc 0 T → 0 < deriv f t) : StrictMonoOn f (Icc 0 T) := by
  intro s hs t ht hst
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have ac' : AbsolutelyContinuousOnInterval f s t :=
    ac.mono (by rwa [uIcc_of_le hst.le, uIcc_of_le hT.le])
  have h : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 < deriv f r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [pos] with r hr hr' using hr (sub (Ioc_subset_Icc_self hr'))
  have hn : volume.restrict (Ioc s t) {r | 0 < deriv f r} ≠ 0 := by
    rw [measure_congr (show {r | 0 < deriv f r} =ᵐ[volume.restrict (Ioc s t)] univ by
      filter_upwards [h] with r hr using propext (iff_of_true hr (mem_univ r))),
      Measure.restrict_apply_univ]
    exact (Real.volume_Ioc ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
  have hi := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (f := fun _ => 0) hst.le intervalIntegrable_const ac'.intervalIntegrable_deriv
    (h.mono fun _ hr => hr.le) hn
  simpa [ac'.integral_deriv_eq_sub, sub_pos] using hi

def weighted (D : Data E) (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (a t : ℝ) :=
  Real.exp (-a * t) * phi D x p t

private theorem monotone {a : ℝ} (hT : 0 < D.T) (hg : Differentiable ℝ D.g)
    (hm : Differentiable ℝ D.M) (geo : geometric D a)
    (hx : feasible D x u) (hp : adjoint D x u p) :
    StrictMonoOn (weighted D x p a) (Icc 0 D.T) := by
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-a * t)) := by fun_prop
  apply increasing hT (he.contDiffOn.absolutelyContinuousOnInterval.mul hp.2.1)
  filter_upwards [hx.2.2.2.2,hp.2.2.2] with t ht ha ht'
  obtain ⟨dp,hdp,eq⟩ := ha ht'
  have dx := (ht ht').2
  have dphi := (hdp.clm_apply ((hg (x t)).hasFDerivAt.comp_hasDerivAt t dx)).add
    ((hm (x t)).hasFDerivAt.comp_hasDerivAt t dx)
  have dw := (((hasDerivAt_id' t).const_mul (-a)).exp).mul dphi
  have br := congrArg (p t) (geo (x t)).1
  rw [map_sub, map_smul, smul_eq_mul] at br
  change 0 < deriv (fun s => Real.exp (-a * s) * phi D x p s) t
  unfold phi
  apply lt_of_lt_of_eq _ dw.deriv.symm
  simp only [Pi.add_apply, Function.comp_apply, eq, A, B, map_add, map_smul, smul_eq_mul]
  have hh := mul_pos (Real.exp_pos (-a * t)) (sub_pos.mpr (geo (x t)).2)
  linarith only [hh, congrArg (fun r : ℝ => Real.exp (-a * t) * r) br]

private theorem cut {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Icc 0 T)) (hm : StrictMonoOn f (Icc 0 T)) :
    ∃ τ ∈ Icc 0 T, ∀ t ∈ Icc 0 T, (t < τ → f t < 0) ∧ (τ < t → 0 < f t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have h1 : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  by_cases hl : 0 ≤ f 0
  · exact ⟨0,h0,fun t ht => ⟨fun h => False.elim (ht.1.not_gt h),
      fun h => hl.trans_lt (hm h0 ht h)⟩⟩
  by_cases hr : f T ≤ 0
  · exact ⟨T,h1,fun t ht => ⟨fun h => (hm ht h1 h).trans_le hr,
      fun h => False.elim (ht.2.not_gt h)⟩⟩
  obtain ⟨τ,hτ,hz⟩ := intermediate_value_Icc hT.le hc
    (show (0 : ℝ) ∈ Icc (f 0) (f T) from ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩)
  exact ⟨τ,hτ,fun t ht => ⟨fun h => (hm ht hτ h).trans_eq hz,
    fun h => hz.symm.trans_lt (hm hτ ht h)⟩⟩

end Bolza

theorem OMA.solution : type_of% @OMA.S_mo_323076_c2.main := by
  intro E _ _ _ D a x u p hT _ hg _ hm he geo hx opt hp hr
  have mono := Bolza.monotone hT (hg.differentiable one_ne_zero)
    (hm.differentiable one_ne_zero) geo hx hp
  constructor
  · intro s hs t ht zs zt
    apply mono.injOn hs ht
    simp [Bolza.weighted, zs, zt]
  have hc : ContinuousOn (Bolza.weighted D x p a) (Icc 0 D.T) := by
    have hc' := hp.2.1.continuousOn
    rw [uIcc_of_le hT.le] at hc'
    exact ContinuousOn.mul (by fun_prop : ContinuousOn
      (fun t : ℝ => Real.exp (-a * t)) (Icc 0 D.T)) hc'
  obtain ⟨τ,hτ,sign⟩ := Bolza.cut hT hc mono
  refine ⟨τ,hτ,?_⟩
  have ne : ∀ᵐ t : ℝ, t ≠ τ := by
    simp [ae_iff]
  filter_upwards [ne,hx.2.2.2.2,Bolza.minimum (he.differentiable one_ne_zero) opt hp hr]
    with t hn ht hmin ht'
  have hu := (ht ht').1
  have ep := Real.exp_pos (-a * t)
  split_ifs with h
  · have neg := neg_of_mul_neg_right (show Real.exp (-a * t) * phi D x p t < 0 from
      (sign t ht').1 h) ep.le
    exact le_antisymm hu.2 (le_of_not_gt fun hh =>
      (hmin ht' 1 ⟨zero_le_one,le_rfl⟩).not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hh) neg))
  · have pos := pos_of_mul_pos_right (show 0 < Real.exp (-a * t) * phi D x p t from
      (sign t ht').2 (lt_of_le_of_ne (not_lt.mp h) hn.symm)) ep.le
    exact le_antisymm (le_of_not_gt fun hh =>
      (hmin ht' 0 ⟨le_rfl,zero_le_one⟩).not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hh) pos)) hu.1
