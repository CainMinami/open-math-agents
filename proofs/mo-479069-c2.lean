import OMAStatements.S_mo_479069_c2
import Mathlib

namespace P479069
open OMA.S_mo_479069_c2 Filter Topology

private lemma lim_eq (φ ψ : ℂ → ℂ) (hφ : ContinuousAt φ 0) (hψ : ContinuousAt ψ 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), φ t = ψ t) : φ 0 = ψ 0 := by
  have := NormedField.nhdsNE_neBot (0 : ℂ)
  exact tendsto_nhds_unique ((hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hψ.tendsto.mono_left nhdsWithin_le_nhds)

private lemma dslope_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

private lemma factor (f : ℂ → ℂ) (h0 : f 0 = 0) (t : ℂ) : f t = t * dslope f 0 t := by
  have := sub_smul_dslope f 0 t
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

private lemma key (g1 g2 : ℂ → ℂ) (h1 : AnalyticAt ℂ g1 0) (h2 : AnalyticAt ℂ g2 0) (z1 : g1 0 = 0)
    (z2 : g2 0 = 0) (he : ∀ᶠ t in 𝓝 (0 : ℂ), g2 t ^ 2 - g1 t ^ 3 = 0) :
    deriv g1 0 = 0 ∧ deriv g2 0 = 0 := by
  set k := dslope g1 0
  set m := dslope g2 0
  have hk : ContinuousAt k 0 := continuousAt_dslope_same.2 h1.differentiableAt
  have hma : AnalyticAt ℂ m 0 := dslope_analytic h2
  have hm : ContinuousAt m 0 := hma.continuousAt
  have hk0 : k 0 = deriv g1 0 := dslope_same _ _
  have hm0 : m 0 = deriv g2 0 := dslope_same _ _
  have he' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ g2 t ^ 2 - g1 t ^ 3 = 0 :=
    (eventually_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)
  -- first `m 0 = 0`
  have hb : m 0 = 0 := by
    have := lim_eq (fun t => m t ^ 2) (fun t => t * k t ^ 3) (hm.pow 2)
      (continuousAt_id.mul (hk.pow 3)) (he'.mono fun t ⟨ht, h⟩ => by
        rw [factor g1 z1 t, factor g2 z2 t] at h
        have : t ^ 2 * (m t ^ 2 - t * k t ^ 3) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h') ht
        · exact sub_eq_zero.mp h')
    simpa using this
  set n := dslope m 0
  have hn : ContinuousAt n 0 := continuousAt_dslope_same.2 hma.differentiableAt
  have ha : k 0 = 0 := by
    have := lim_eq (fun t => t * n t ^ 2) (fun t => k t ^ 3) (continuousAt_id.mul (hn.pow 2))
      (hk.pow 3) (he'.mono fun t ⟨ht, h⟩ => by
        have hmt : dslope g2 0 t = t * n t := factor m hb t
        rw [factor g1 z1 t, factor g2 z2 t, hmt] at h
        have : t ^ 3 * (t * n t ^ 2 - k t ^ 3) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h') ht
        · exact sub_eq_zero.mp h')
    simp at this
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this.symm
  exact ⟨hk0 ▸ ha, hm0 ▸ hb⟩

end P479069

open P479069 OMA.S_mo_479069_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_479069_c2.main := by
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, g0, ga, ge, gd⟩
    have a1 : AnalyticAt ℂ (fun t => (g t).1) 0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ga
    have a2 : AnalyticAt ℂ (fun t => (g t).2) 0 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ga
    have d1 : HasDerivAt (fun t => (g t).1) v.1 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 gd
    have d2 : HasDerivAt (fun t => (g t).2) v.2 0 :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 gd
    obtain ⟨e1, e2⟩ := key _ _ a1 a2 (by simp [g0]) (by simp [g0]) (ge.mono fun t h => by simpa [cusp] using h)
    rw [d1.deriv] at e1
    rw [d2.deriv] at e2
    exact Prod.ext e1 e2
  · rintro rfl
    exact ⟨fun _ => 0, rfl, analyticAt_const, Filter.Eventually.of_forall fun t => by simp [cusp],
      hasDerivAt_const 0 0⟩
