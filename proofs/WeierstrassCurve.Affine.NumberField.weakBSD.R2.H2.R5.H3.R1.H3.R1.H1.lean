import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1_H3_R1
import Mathlib

/-! Two separate bounds on values of the continuation at related arguments. -/

open Filter Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1_H3_R1.H1 := by
  intro L m hL hm
  obtain ⟨g,hg,hne,hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hf : Tendsto (fun z : ℂ => 2*z-1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : ContinuousAt (fun z : ℂ => 2*z-1) 1 := by fun_prop
      simpa [show (2 : ℂ) - 1 = 1 by norm_num] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ 1 at hz
      change 2*z-1 ≠ 1
      intro he
      apply hz
      linear_combination he / 2
  have hnear : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun z : ℂ => (2 : ℂ)^m * (g (2*z-1) / g z))
      (𝓝[≠] 1) (𝓝 ((2 : ℂ)^m)) := by
    have h := ((hnear.comp hf).div hnear hne).const_mul ((2 : ℂ)^m)
    rw [div_self hne,mul_one] at h
    exact h
  have hs : Tendsto (fun z : ℂ => L (2*z-1) / L z) (𝓝[≠] 1) (𝓝 ((2 : ℂ)^m)) := by
    apply hr.congr'
    filter_upwards [hfac,hf.eventually hfac,self_mem_nhdsWithin,
      hnear.eventually (eventually_ne_nhds hne)] with z hz hw h1 hu
    change z ≠ 1 at h1
    change L (2*z-1) = (2*z-1-1)^m * g (2*z-1) at hw
    rw [hz,hw,smul_eq_mul,show 2*z-1-1 = 2*(z-1) by ring,mul_zpow]
    have hn := zpow_ne_zero m (sub_ne_zero.mpr h1)
    field_simp
  simpa only [norm_zpow,Complex.norm_two] using hs.norm

