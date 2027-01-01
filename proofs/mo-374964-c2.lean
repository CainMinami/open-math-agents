import OMAStatements.S_mo_374964_c2
import Mathlib

namespace W374964
open OMA.S_mo_374964_c2 Filter Topology

private lemma c2_d {H : ℝ → ℝ} {t : ℝ} (hH : ContDiffAt ℝ 2 H t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ H s) ∧ DifferentiableAt ℝ (deriv H) t := by
  constructor
  · filter_upwards [hH.eventually (by simp)] with s hs using hs.differentiableAt (by norm_num)
  · have h1 : ContDiffAt ℝ 1 (fderiv ℝ H) t := hH.fderiv_right (by norm_num)
    have h2 := (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
    exact h2

private lemma oneD {H L : ℝ → ℝ} {t : ℝ} (hH : ContDiffAt ℝ 2 H t) (hL : ContDiffAt ℝ 2 L t) (h0 : H t ≠ 0) :
    deriv (fun s => deriv (fun r => H r * L r) s - 2 * deriv H s / H s * (H s * L s)) t
      = H t * deriv (deriv L) t - deriv (deriv H) t * L t := by
  obtain ⟨a1, a2⟩ := c2_d hH
  obtain ⟨b1, b2⟩ := c2_d hL
  have e : (fun s => deriv (fun r => H r * L r) s - 2 * deriv H s / H s * (H s * L s)) =ᶠ[𝓝 t]
      fun s => H s * deriv L s - deriv H s * L s := by
    filter_upwards [a1, b1, hH.continuousAt.eventually_ne h0] with s h1 h2 h3
    have := (h1.hasDerivAt.mul h2.hasDerivAt).deriv
    have e2 : deriv (fun r => H r * L r) s = deriv H s * L s + H s * deriv L s := this
    rw [e2]; field_simp; ring
  rw [e.deriv_eq]
  have := ((a1.self_of_nhds.hasDerivAt.mul b2.hasDerivAt).sub (a2.hasDerivAt.mul b1.self_of_nhds.hasDerivAt)).deriv
  refine Eq.trans this ?_
  ring

private lemma logd {c x : ℝ} (hc : 0 ≤ c) (hx : x ^ 2 + c ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + c))) x ∧
    deriv (deriv (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + c)))) x = (c - x ^ 2) / (x ^ 2 + c) ^ 2 := by
  have e : (fun t : ℝ => Real.log (Real.sqrt (t ^ 2 + c))) = fun t => Real.log (t ^ 2 + c) / 2 := by
    funext t; rw [Real.log_sqrt (by positivity)]
  rw [e]
  have hp : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * s) s := fun s => by
    simpa using (hasDerivAt_pow 2 s).add_const c
  constructor
  · exact ((by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2 + c) x).log hx).div_const 2
  · have e1 : deriv (fun t : ℝ => Real.log (t ^ 2 + c) / 2) =ᶠ[𝓝 x] fun t => t / (t ^ 2 + c) := by
      filter_upwards [(hp x).continuousAt.eventually_ne hx] with s hs
      rw [(((hp s).log hs).div_const 2).deriv]; field_simp
    have := ((hasDerivAt_id x).div (hp x) hx).deriv
    rw [e1.deriv_eq]
    refine Eq.trans this ?_
    congr 1; simp; ring

private lemma big {α : Type} {l : Filter α} [l.NeBot] {F L : α → ℝ} {a b : ℝ} (hF : Tendsto F l (𝓝 a))
    (hL : Tendsto L l atBot) (hFL : Tendsto (fun x => F x * L x) l (𝓝 b)) : a = 0 := by
  have h1 : Tendsto (fun x => F x * L x * (L x)⁻¹) l (𝓝 (b * 0)) := hFL.mul hL.inv_tendsto_atBot
  have h2 : F =ᶠ[l] fun x => F x * L x * (L x)⁻¹ := by
    filter_upwards [hL.eventually_lt_atBot 0] with x hx
    have := hx.ne; field_simp
  have := tendsto_nhds_unique hF (h1.congr' h2.symm)
  simpa using this

private lemma rpos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  rcases eq_or_ne p.1 0 with h | h
  · have : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    positivity
  · positivity

private lemma rtend : Tendsto (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have h := this.tendsto 0
    simp only [Prod.fst_zero, Prod.snd_zero] at h
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp using Real.sqrt_pos.2 (rpos hp)

private lemma logbot : Tendsto logNorm (𝓝[≠] 0) atBot := Real.tendsto_log_nhdsGT_zero.comp rtend

private lemma nlog : Tendsto (fun p : ℝ × ℝ => ‖p‖ * logNorm p) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have h2 := (h1.comp rtend).norm
  rw [norm_zero] at h2
  refine squeeze_zero_norm (fun p => ?_) h2
  have : ‖p‖ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_ <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  simp only [Function.comp, norm_mul, norm_norm]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (this.trans (le_abs_self _)) (norm_nonneg _)

private lemma quad {h : ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h 0) (h0 : fderiv ℝ h 0 = 0) :
    ∃ K : ℝ, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖h p - h 0‖ ≤ K * ‖p‖ * ‖p‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) 0 := hh.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ h s := by
    filter_upwards [hh.eventually (by simp)] with s hs using hs.differentiableAt (by norm_num)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (eventually_mem_set.2 ht))
  refine ⟨K, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr] with p hp
  have hsub : Metric.closedBall (0 : ℝ × ℝ) ‖p‖ ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by simpa using hp)
  have := (convex_closedBall (0 : ℝ × ℝ) ‖p‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h) (C := K * ‖p‖)
    (fun x hx => (hb x (hsub hx)).1) (fun x hx => ?_) (x := 0) (y := p) (by simp) (by simp)
  · simpa using this
  · have h3 := hK.dist_le_mul x (hb x (hsub hx)).2 0 (hb 0 (Metric.mem_ball_self hr)).2
    rw [h0, dist_zero_right, dist_zero_right] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by simpa using hx) K.2)

private lemma dxf {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p) :
    dx h p = fderiv ℝ h p (1, 0) ∧ dy h p = fderiv ℝ h p (0, 1) :=
  ⟨(HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 hh.hasFDerivAt ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))).deriv,
   (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 hh.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2))).deriv⟩

private lemma pde {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : ContDiffAt ℝ 2 h p) (hn : h p ≠ 0) (hp : p ≠ 0)
    (hl : dx (dx h) p + dy (dy h) p = 0) : adjoint (drift h) (fun q => h q * logNorm q) p = 0 := by
  have hr := rpos hp
  have l1 := logd (c := p.2 ^ 2) (x := p.1) (by positivity) hr.ne'
  have l2 := logd (c := p.1 ^ 2) (x := p.2) (by positivity) (by rw [add_comm]; exact hr.ne')
  have a1 : ContDiffAt ℝ 2 (fun t => h (t, p.2)) p.1 :=
    ContDiffAt.comp (f := fun t : ℝ => (t, p.2)) p.1 hh (by fun_prop)
  have a2 : ContDiffAt ℝ 2 (fun t => h (p.1, t)) p.2 :=
    ContDiffAt.comp (f := fun t : ℝ => (p.1, t)) p.2 hh (by fun_prop)
  have e1 := oneD a1 l1.1 hn
  have e2 := oneD a2 l2.1 hn
  rw [l1.2] at e1
  rw [l2.2] at e2
  have c : (fun t : ℝ => logNorm (p.1, t)) = fun t => Real.log (Real.sqrt (t ^ 2 + p.1 ^ 2)) := by
    funext t; simp only [logNorm]; rw [add_comm]
  have c' : ∀ t : ℝ, Real.log (Real.sqrt (t ^ 2 + p.1 ^ 2)) = logNorm (p.1, t) := fun t => (congrFun c t).symm
  simp only [c'] at e2
  have f1 : dx (fun q => dx (fun q => h q * logNorm q) q - (drift h q).1 * (h q * logNorm q)) p = _ := e1
  have f2 : dy (fun q => dy (fun q => h q * logNorm q) q - (drift h q).2 * (h q * logNorm q)) p = _ := e2
  rw [adjoint, f1, f2]
  have g1 : deriv (deriv fun t => h (t, p.2)) p.1 = dx (dx h) p := rfl
  have g2 : deriv (deriv fun t => h (p.1, t)) p.2 = dy (dy h) p := rfl
  rw [g1, g2, eq_neg_of_add_eq_zero_left hl]
  have g3 : Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = logNorm p := rfl
  rw [g3]
  have : p.2 ^ 2 + p.1 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := add_comm _ _
  rw [this]
  field_simp
  ring

private lemma lead {h : ℝ × ℝ → ℝ} (hh : DifferentiableAt ℝ h 0) :
    Tendsto (fun p => h p * logNorm p - h 0 * logNorm p) (𝓝[≠] 0) (𝓝 0) := by
  have hO : (fun p => h p - h 0) =O[𝓝[≠] 0] fun p : ℝ × ℝ => ‖p‖ := by
    have := hh.hasFDerivAt.isBigO_sub
    simpa using (this.mono nhdsWithin_le_nhds).norm_right
  have := (hO.mul (Asymptotics.isBigO_refl logNorm _)).trans_tendsto nlog
  exact this.congr fun p => by ring

private lemma crit {h : ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h 0) (c : ℝ) :
    (∃ H : ℝ × ℝ → ℝ, DifferentiableAt ℝ H 0 ∧
        ∀ᶠ p in 𝓝[≠] (0 : ℝ × ℝ), h p * logNorm p = c * logNorm p + H p) ↔ c = h 0 ∧ fderiv ℝ h 0 = 0 := by
  have hd : DifferentiableAt ℝ h 0 := hh.differentiableAt (by norm_num)
  constructor
  · rintro ⟨H, dH, e⟩
    have hc : h 0 - c = 0 := by
      refine big (l := 𝓝[≠] (0 : ℝ × ℝ)) (F := fun p => h p - c) (b := H 0)
        ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const c) logbot ?_
      refine (dH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [e] with p hp
      linarith
    have hc' : c = h 0 := by linarith
    subst hc'
    refine ⟨rfl, ?_⟩
    have H0 : H 0 = 0 := by
      refine tendsto_nhds_unique ((dH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_) (lead hd)
      filter_upwards [e] with p hp
      linarith
    refine ContinuousLinearMap.ext fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have ds : ∀ F : ℝ × ℝ → ℝ, DifferentiableAt ℝ F 0 →
        Tendsto (fun t : ℝ => t⁻¹ * (F (t • v) - F 0)) (𝓝[≠] 0) (𝓝 (fderiv ℝ F 0 v)) := fun F hF => by
      have h1 : HasDerivAt (fun t : ℝ => F (0 + t • v)) (fderiv ℝ F 0 v) 0 := hF.hasFDerivAt.hasLineDerivAt v
      simpa using hasDerivAt_iff_tendsto_slope_zero.1 h1
    have tv : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => t • v := by fun_prop
        have h := this.tendsto 0
        rw [zero_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using smul_ne_zero ht hv
    refine big (ds h hd) (logbot.comp tv) ((ds H dH).congr' ?_)
    filter_upwards [tv.eventually e] with t ht
    rw [H0]
    simp only [Function.comp]
    linear_combination (-t⁻¹) * ht
  · rintro ⟨rfl, h0⟩
    refine ⟨fun p => (h p - h 0) * logNorm p, ?_, Eventually.of_forall fun p => by ring⟩
    obtain ⟨K, hK⟩ := quad hh h0
    refine HasFDerivAt.differentiableAt (f' := 0) ?_
    rw [hasFDerivAt_iff_tendsto]
    have : Tendsto (fun p : ℝ × ℝ => K * |‖p‖ * logNorm p|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using nlog.abs.const_mul K
    have h3 : Tendsto (fun p : ℝ × ℝ => ‖p - 0‖⁻¹ * ‖(h p - h 0) * logNorm p - (h 0 - h 0) * logNorm 0
        - (0 : ℝ × ℝ →L[ℝ] ℝ) (p - 0)‖) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun p => by positivity) ?_ this
      filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with p hp hp0
      have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp0
      simp only [sub_zero, sub_self, zero_mul, zero_apply, norm_mul, abs_mul, abs_norm]
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ K * ‖p‖ * ‖p‖ * ‖logNorm p‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ = _ := by rw [Real.norm_eq_abs]; ring
    have h4 := continuousWithinAt_compl_self.1 (show ContinuousWithinAt (fun p : ℝ × ℝ => ‖p - 0‖⁻¹ * ‖(h p - h 0) * logNorm p - (h 0 - h 0) * logNorm 0
        - (0 : ℝ × ℝ →L[ℝ] ℝ) (p - 0)‖) {0}ᶜ 0 by simpa [ContinuousWithinAt] using h3)
    simpa [ContinuousAt] using h4

end W374964

open W374964 OMA.S_mo_374964_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_374964_c2.main := by
  intro Ω h hΩ h0 hh hn hl
  have hc : ∀ p ∈ Ω, ContDiffAt ℝ 2 h p := fun p hp => hh.contDiffAt (hΩ.mem_nhds hp)
  have hd := (hc 0 h0).differentiableAt (by norm_num)
  refine ⟨fun p hp hp0 => pde (hc p hp) (hn p hp) hp0 (hl p hp), lead hd, fun c => ?_⟩
  rw [crit (hc 0 h0) c]
  refine and_congr_right fun _ => ?_
  have h00 := hn 0 h0
  simp only [drift, (dxf hd).1, (dxf hd).2, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, h00, or_false,
    mul_eq_zero, two_ne_zero, false_or]
  constructor
  · intro e; simp [e]
  · rintro ⟨e1, e2⟩
    ext <;> simp [e1, e2]
