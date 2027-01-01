import OMAStatements.S_arxiv_1904_10858_c2
import Mathlib


open OMA.S_arxiv_1904_10858_c2

namespace Knapp
open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

variable {d : ℕ}

theorem exists_bump : ∃ g : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ), 𝓕 (g : (EuclideanSpace ℝ (Fin d)) → ℂ) 0 ≠ 0 := by
  let φ : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d))) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : HasCompactSupport (fun x => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : (EuclideanSpace ℝ (Fin d)) => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  refine ⟨hc.toSchwartzMap hs, ?_⟩
  rw [Real.fourier_eq]
  have : ∫ v : (EuclideanSpace ℝ (Fin d)), (φ v : ℝ) ≠ 0 := φ.integral_pos.ne'
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  change ∫ v : (EuclideanSpace ℝ (Fin d)), ((φ v : ℝ) : ℂ) ≠ 0
  rw [integral_complex_ofReal]
  exact_mod_cast this

noncomputable def dil (g : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (t : ℝ) (ht : t ≠ 0) : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht) : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (EuclideanSpace ℝ (Fin d))) g

theorem dil_apply (g : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (t : ℝ) (ht : t ≠ 0) (x : (EuclideanSpace ℝ (Fin d))) : dil g t ht x = g (t • x) := rfl

theorem fourier_dil (g : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (t : ℝ) (ht : 0 < t) (ξ : (EuclideanSpace ℝ (Fin d))) :
    𝓕 (dil g t ht.ne' : (EuclideanSpace ℝ (Fin d)) → ℂ) ξ = ((t ^ d)⁻¹ : ℝ) • 𝓕 (g : (EuclideanSpace ℝ (Fin d)) → ℂ) (t⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun v => Real.fourierChar (-inner ℝ v (t⁻¹ • ξ)) • g v) t
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at this
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [dil_apply, inner_smul_left, inner_smul_right]
  congr 3
  simp; field_simp

theorem norm_dil (g : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (t : ℝ) (ht : 0 < t) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (dil g t ht.ne') (ENNReal.ofReal p) volume =
      ENNReal.ofReal (t ^ (-(d : ℝ) / p)) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have h1 : eLpNorm (dil g t ht.ne') (ENNReal.ofReal p) volume =
      eLpNorm g (ENNReal.ofReal p) ((volume : Measure (EuclideanSpace ℝ (Fin d))).map (t • ·)) := by
    rw [eLpNorm_map_measure g.continuous.aestronglyMeasurable (measurable_const_smul t).aemeasurable]
    rfl
  rw [h1, Measure.map_addHaar_smul _ ht.ne', finrank_euclideanSpace_fin,
    eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le,
    abs_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  congr 1

theorem avg_lower (s : ℝ) (hs : 0 < s) (h : (EuclideanSpace ℝ (Fin d)) → ℂ) (x : (EuclideanSpace ℝ (Fin d))) (hx : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) 1)
    (ρ A : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 ≤ A) (hh : ∀ ξ ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) ρ, A ≤ ‖h ξ‖) :
    ENNReal.ofReal ((ρ / 2) ^ ((d : ℝ) / s) * A) ≤ maximalFn s h x := by
  have hsub : Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) ρ ⊆ Metric.ball x 2 := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    rw [Metric.mem_closedBall, dist_comm] at hx
    linarith [dist_triangle y 0 x]
  have hV0 : volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : ENNReal.ofReal ((ρ / 2) ^ (d : ℝ) * A ^ s) ≤
      ⨍⁻ y in Metric.ball x 2, ‖h y‖ₑ ^ s ∂volume := by
    rw [setLAverage_eq, Measure.addHaar_ball_of_pos volume x (by norm_num : (0:ℝ) < 2),
      finrank_euclideanSpace_fin]
    have h2 : ENNReal.ofReal (A ^ s) * (ENNReal.ofReal (ρ ^ d) * volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1)) ≤
        ∫⁻ y in Metric.ball x 2, ‖h y‖ₑ ^ s ∂volume := by
      have h3 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 hρ
      rw [finrank_euclideanSpace_fin] at h3
      rw [← h3, ← setLIntegral_const]
      refine (setLIntegral_mono_ae' measurableSet_ball ?_).trans (lintegral_mono_set hsub)
      refine Filter.Eventually.of_forall fun y hy => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg hA hs.le, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hh y hy)) hs.le
    refine le_trans ?_ (ENNReal.div_le_div_right h2 _)
    rw [← mul_assoc, ENNReal.mul_div_mul_right _ _ hV0 hVt, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_natCast, div_pow]
    apply le_of_eq; ring
  have h4 : ENNReal.ofReal ((ρ / 2) ^ (d : ℝ) * A ^ s) ≤
      ⨆ r : Set.Ioi (0 : ℝ), ⨍⁻ y in Metric.ball x r, ‖h y‖ₑ ^ s ∂volume :=
    h1.trans (le_iSup (fun r : Set.Ioi (0 : ℝ) => ⨍⁻ y in Metric.ball x r, ‖h y‖ₑ ^ s ∂volume)
      ⟨2, by norm_num⟩)
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h4 (by positivity : 0 ≤ 1 / s))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hA, mul_one_div_cancel hs.ne', Real.rpow_one, mul_one_div]

theorem necessary (σ : Measure (EuclideanSpace ℝ (Fin d))) (s p q : ℝ) (hd : 0 < d) (hσ : σ (Metric.closedBall 0 1) ≠ 0)
    (hs : 0 < s) (hp : 1 ≤ p) (hq : 0 < q) (H : MaximalRestriction σ s p q) : 1 - 1 / p ≤ 1 / s := by
  obtain ⟨C, hC⟩ := H
  obtain ⟨g, hg⟩ := exists_bump (d := d)
  have hcont : Continuous (𝓕 (g : (EuclideanSpace ℝ (Fin d)) → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).continuous
  set c : ℝ := ‖𝓕 (g : (EuclideanSpace ℝ (Fin d)) → ℂ) 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.2 hg)
  have hev : ∀ᶠ ξ in nhds (0 : (EuclideanSpace ℝ (Fin d))), c < ‖𝓕 (g : (EuclideanSpace ℝ (Fin d)) → ℂ) ξ‖ :=
    hcont.norm.continuousAt.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.2 hg))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  set S := eLpNorm (fun _ : (EuclideanSpace ℝ (Fin d)) => (1 : ℝ≥0∞)) (ENNReal.ofReal q) (σ.restrict (Metric.closedBall 0 1))
  have hS : S ≠ 0 := by
    have hq' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
    have hm : σ.restrict (Metric.closedBall 0 1) ≠ 0 := by
      rwa [Ne, Measure.restrict_eq_zero]
    simp only [S]
    rw [eLpNorm_const _ hq' hm, Measure.restrict_apply_univ]
    simp [ENNReal.rpow_eq_zero_iff, hσ, hq.le]
  set G := eLpNorm g (ENNReal.ofReal p) volume
  have hG : G ≠ ⊤ := (g.memLp _ _).eLpNorm_ne_top
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ENNReal.ofReal ((ρ * t / 2) ^ ((d : ℝ) / s) * ((t ^ d)⁻¹ * c)) * S ≤
        C * (ENNReal.ofReal (t ^ (-(d : ℝ) / p)) * G) := by
    intro t ht ht1
    rw [← norm_dil g t ht p hp]
    refine le_trans ?_ (hC (dil g t ht.ne'))
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Metric.closedBall 0 1)))
    set K := ENNReal.ofReal ((ρ * t / 2) ^ ((d : ℝ) / s) * ((t ^ d)⁻¹ * c))
    have : K * S = eLpNorm (fun _ : (EuclideanSpace ℝ (Fin d)) => K) (ENNReal.ofReal q) (σ.restrict (Metric.closedBall 0 1)) := by
      have hq' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
      have hm : σ.restrict (Metric.closedBall 0 1) ≠ 0 := by
        rwa [Ne, Measure.restrict_eq_zero]
      simp only [S]
      rw [eLpNorm_const _ hq' hm, eLpNorm_const _ hq' hm]
      simp
    rw [this]
    refine eLpNorm_mono_enorm_ae ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    refine avg_lower s hs _ x hx (ρ * t) _ (by positivity)
      (mul_le_one₀ (min_le_right _ _) ht.le ht1) (by positivity) ?_
    intro ξ hξ
    rw [fourier_dil g t ht, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (hrb _ ?_).le (by positivity)
    rw [mem_ball_zero_iff] at hξ ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ht, mul_comm]
    exact hξ.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  -- pass to real numbers
  by_contra hcon
  push Not at hcon
  set S' := min S 1
  have hS' : 0 < S'.toReal := ENNReal.toReal_pos (by simp [S', hS]) (by simp [S'])
  set a : ℝ := (d : ℝ) / s + (d : ℝ) / p - d
  have ha : a < 0 := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have : a = d * (1 / s - (1 - 1 / p)) := by simp only [a]; ring
    rw [this]; exact mul_neg_of_pos_of_neg hd' (by linarith)
  have real : ∀ t : ℝ, 0 < t → t ≤ 1 →
      t ^ a * ((ρ / 2) ^ ((d : ℝ) / s) * c * S'.toReal) ≤ C * G.toReal := by
    intro t ht ht1
    have h1 := (mul_le_mul_right (min_le_left S 1) _).trans (key t ht ht1)
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h2
    have e1 : (ρ * t / 2) ^ ((d : ℝ) / s) = (ρ / 2) ^ ((d : ℝ) / s) * t ^ ((d : ℝ) / s) := by
      rw [← Real.mul_rpow (by positivity) ht.le]; congr 1; ring
    have e2 : t ^ a = t ^ ((d : ℝ) / s) * (t ^ d)⁻¹ * t ^ ((d : ℝ) / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; simp only [a]; ring
    have e3 : t ^ (-(d : ℝ) / p) * t ^ ((d : ℝ) / p) = 1 := by
      rw [← Real.rpow_add ht, neg_div, neg_add_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos ht ((d : ℝ) / p)).le
    rw [e1] at h3
    calc _ = _ := by rw [e2]; ring
      _ ≤ _ := h3
      _ = _ := by linear_combination C * G.toReal * e3
  have hk : 0 < (ρ / 2) ^ ((d : ℝ) / s) * c * S'.toReal := by positivity
  have hlim := (tendsto_rpow_neg_nhdsGT_zero ha).atTop_mul_const hk
  have hev2 := (hlim.eventually_gt_atTop (C * G.toReal)).and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
  obtain ⟨t, h1, h2⟩ := hev2.exists
  exact absurd (real t h2.1 h2.2) (not_le.2 h1)

end Knapp

open Knapp in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858_c2.main := by
  refine ⟨fun d σ s p q hd hσ hs hp hq H => necessary σ s p q hd hσ hs hp hq H, fun s hs H => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : 1 / s < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hcon
  have h0 : 0 < 1 / s := by positivity
  obtain ⟨u, hu1, hu2⟩ := exists_between h1
  have hu : 0 < u := h0.trans hu1
  have hu3 : 0 < 1 - u := by linarith
  have hσ : arcLength (Metric.closedBall 0 1) ≠ 0 := by
    have hm : Measurable fun θ : ℝ => !₂[Real.cos θ, Real.sin θ] := by fun_prop
    rw [arcLength, MeasureTheory.Measure.map_apply hm Metric.isClosed_closedBall.measurableSet]
    have : (fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]) ⁻¹' (Metric.closedBall 0 1) = Set.univ := by
      ext θ
      simp [EuclideanSpace.norm_eq]
    rw [this]
    simp [Real.pi_pos]
  have := necessary arcLength s (1 / (1 - u)) (1 / (3 * u)) (by norm_num) hσ hs
    (by rw [le_div_iff₀ hu3]; linarith) (by positivity)
    (H _ _ (by rw [le_div_iff₀ hu3]; linarith) (by rw [div_lt_div_iff₀ hu3 (by norm_num)]; linarith)
      (by rw [le_div_iff₀ (by positivity)]; linarith) (by apply le_of_eq; field_simp; ring))
  rw [one_div_one_div] at this
  linarith
