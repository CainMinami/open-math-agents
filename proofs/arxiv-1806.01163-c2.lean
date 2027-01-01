import OMAStatements.S_arxiv_1806_01163_c2
import Mathlib

namespace OMA.P_arxiv_1806_01163_c2

open OMA.S_arxiv_1806_01163_c2 Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma far_point (S : Set E) (q p : E) (hp : p ∈ S) (hfar : ∀ y ∈ S, ‖y - q‖ ≤ ‖p - q‖)
    (hpq : p ≠ q) (s : ℝ) (hs : 1 < s) :
    StronglyExposingProjection S (q + s • (p - q)) p := by
  set w := p - q with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hpq
  have hxp : q + s • w - p = (s - 1) • w := by
    rw [sub_smul, one_smul, hw]; abel
  have hs1 : 0 < s - 1 := by linarith
  have key : ∀ y ∈ S, ⟪w, y⟫ ≤ ⟪w, p⟫ := by
    intro y hy
    have h1 : ⟪w, y - q⟫ ≤ ‖w‖ * ‖y - q‖ := real_inner_le_norm _ _
    have h2 : ‖w‖ * ‖y - q‖ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left (hfar y hy) (norm_nonneg _)
    have h3 : ⟪w, w⟫ = ‖w‖ * ‖w‖ := real_inner_self_eq_norm_mul_norm w
    have h4 : ⟪w, w⟫ = ⟪w, p⟫ - ⟪w, q⟫ := by rw [hw, inner_sub_right]
    rw [inner_sub_right] at h1
    linarith
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro h
    have : q + s • w - p = 0 := by rw [h, sub_self]
    rw [hxp] at this
    exact hw0 ((smul_eq_zero.mp this).resolve_left hs1.ne')
  · intro y hy
    have hin : ⟪q + s • w - p, y - p⟫ ≤ 0 := by
      rw [hxp, real_inner_smul_left, inner_sub_right]
      have := key y hy
      nlinarith
    have e : ‖q + s • w - y‖ ^ 2 =
        ‖q + s • w - p‖ ^ 2 - 2 * ⟪q + s • w - p, y - p⟫ + ‖y - p‖ ^ 2 := by
      rw [← norm_sub_sq_real]; congr 2; abel
    have hsq : dist (q + s • w) p ^ 2 ≤ dist (q + s • w) y ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, e]
      nlinarith [sq_nonneg ‖y - p‖]
    nlinarith [dist_nonneg (x := q + s • w) (y := p), dist_nonneg (x := q + s • w) (y := y)]
  · intro y hy
    rw [hxp, real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (key y hy) hs1.le
  · intro u hu hlim
    have hlim' : Tendsto (fun n => ⟪w, u n⟫) atTop (𝓝 ⟪w, p⟫) := by
      have := hlim.const_mul (s - 1)⁻¹
      rw [hxp, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hs1.ne', one_mul] at this
      refine this.congr (fun n => ?_)
      rw [real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hs1.ne', one_mul]
    have hbound : ∀ n, ‖u n - p‖ ≤ Real.sqrt (2 * (⟪w, p⟫ - ⟪w, u n⟫)) := by
      intro n
      apply Real.le_sqrt_of_sq_le
      have e : ‖u n - p‖ ^ 2 = ‖u n - q‖ ^ 2 - 2 * ⟪u n - q, w⟫ + ‖w‖ ^ 2 := by
        rw [← norm_sub_sq_real]; congr 2; rw [hw]; abel
      have h1 : ‖u n - q‖ ≤ ‖w‖ := hfar _ (hu n)
      have h2 : ‖u n - q‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : ‖w‖ ^ 2 = ⟪w, p⟫ - ⟪w, q⟫ := by
        rw [← real_inner_self_eq_norm_sq, hw, inner_sub_right]
      have h4 : ⟪u n - q, w⟫ = ⟪w, u n⟫ - ⟪w, q⟫ := by
        rw [real_inner_comm, inner_sub_right]
      rw [e, h4]
      linarith
    have hg : Tendsto (fun n => Real.sqrt (2 * (⟪w, p⟫ - ⟪w, u n⟫))) atTop (𝓝 0) := by
      have : Tendsto (fun n => 2 * (⟪w, p⟫ - ⟪w, u n⟫)) atTop (𝓝 (2 * (⟪w, p⟫ - ⟪w, p⟫))) :=
        (tendsto_const_nhds.sub hlim').const_mul 2
      rw [sub_self, mul_zero] at this
      have := this.sqrt
      rwa [Real.sqrt_zero] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) hbound hg

lemma ball_point (q x : E) (r : ℝ) (hr : 0 < r) (hx : r < ‖x - q‖) :
    StronglyExposingProjection (closedBall q r) x (q + (r / ‖x - q‖) • (x - q)) := by
  have hn : 0 < ‖x - q‖ := hr.trans hx
  set p := q + (r / ‖x - q‖) • (x - q) with hp
  have hpq : p - q = (r / ‖x - q‖) • (x - q) := by rw [hp]; abel
  have hnorm : ‖p - q‖ = r := by
    rw [hpq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
  have hpmem : p ∈ closedBall q r := by
    rw [mem_closedBall, dist_eq_norm, hnorm]
  have hfar : ∀ y ∈ closedBall q r, ‖y - q‖ ≤ ‖p - q‖ := by
    intro y hy
    rw [hnorm, ← dist_eq_norm]
    exact hy
  have hne : p ≠ q := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm
    exact hr.ne' hnorm.symm
  have hs : 1 < ‖x - q‖ / r := by rw [lt_div_iff₀ hr]; linarith
  have G := far_point (closedBall q r) q p hpmem hfar hne (‖x - q‖ / r) hs
  have hkey : q + (‖x - q‖ / r) • (p - q) = x := by
    rw [hpq, smul_smul, div_mul_div_comm, mul_comm r, div_self (mul_ne_zero hn.ne' hr.ne'),
      one_smul]
    abel
  rw [hkey] at G
  exact G

lemma single_point (C : Set E) (q x : E) (hC : ∀ y ∈ C, y = q) (hq : q ∈ C) (hx : x ≠ q) :
    StronglyExposingProjection C x q := by
  refine ⟨hq, hx, ?_, ?_, ?_⟩
  · intro y hy
    rw [hC y hy]
  · intro y hy
    rw [hC y hy]
  · intro u hu _
    have : u = fun _ => q := funext fun n => hC _ (hu n)
    rw [this]
    exact tendsto_const_nhds

end OMA.P_arxiv_1806_01163_c2

open OMA.S_arxiv_1806_01163_c2 OMA.P_arxiv_1806_01163_c2 Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_01163_c2.main := by
  intro E _ _ _ _ C q r hne hC hr
  have hcont : Continuous fun y : E => ‖y - q‖ := (continuous_id.sub continuous_const).norm
  obtain ⟨p₁, hp₁, hmax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
  have hfar : ∀ y ∈ C, ‖y - q‖ ≤ ‖p₁ - q‖ := fun y hy => hmax hy
  by_cases h : p₁ = q
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set x := q + ((2 * r) / ‖v‖) • v with hxdef
    have hxq : ‖x - q‖ = 2 * r := by
      rw [hxdef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hvn), div_mul_cancel₀ _ hvn.ne']
    have hCq : ∀ y ∈ C, y = q := by
      intro y hy
      have := hfar y hy
      rw [h, sub_self, norm_zero] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hxne : x ≠ q := by
      intro hx
      rw [hx, sub_self, norm_zero] at hxq
      linarith
    refine ⟨x, q, _, single_point C q x hCq (h ▸ hp₁) hxne, ball_point q x r hr ?_⟩
    rw [hxq]
    linarith
  · have hw : 0 < ‖p₁ - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    set s : ℝ := 2 + r / ‖p₁ - q‖ with hsdef
    have hs : 1 < s := by
      have : 0 ≤ r / ‖p₁ - q‖ := div_nonneg hr.le hw.le
      linarith
    refine ⟨q + s • (p₁ - q), p₁, _, far_point C q p₁ hp₁ hfar h s hs, ball_point q _ r hr ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hsdef,
      add_mul, div_mul_cancel₀ _ hw.ne']
    linarith
