import OMAStatements.S_arxiv_2506_01791_c2

namespace OMA.P_arxiv_2506_01791_c2

open OMA.S_arxiv_2506_01791_c2
open scoped RealInnerProductSpace

/-! ### Part 1: Separated parent `rate` vs `rateCorrected` -/

private lemma rate_sep :
    1 + (-9 / 10 : ℝ) + min (rate 2 2 (-9 / 10)) (geom 2 (-9 / 10)) < 0 ∧
    0 < 1 + (-9 / 10 : ℝ) + min (rateCorrected 2 2 (-9 / 10)) (geom 2 (-9 / 10)) := by
  have hg0 : ∀ z : ℝ, geom 0 z = 0 := fun z => by simp [geom]
  have hg1 : ∀ z : ℝ, geom 1 z = z⁻¹ + (z ^ 2)⁻¹ := fun z => by
    simp [geom, Finset.sum_range_succ]
  have hg2 : ∀ z : ℝ, geom 2 z = z⁻¹ + (z ^ 2)⁻¹ + (z ^ 3)⁻¹ + (z ^ 4)⁻¹ := fun z => by
    simp [geom, Finset.sum_range_succ]
  constructor
  · have hrate : rate 2 2 (-9 / 10 : ℝ) < -1 / 10 := by
      unfold rate
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hg0, hg0, hg1, hg1, hg2, hg2]
      norm_num
    have hmin : min (rate 2 2 (-9 / 10 : ℝ)) (geom 2 (-9 / 10 : ℝ)) ≤ rate 2 2 (-9 / 10 : ℝ) :=
      min_le_left _ _
    linarith
  · have hrate : 0 < rateCorrected 2 2 (-9 / 10 : ℝ) := by
      unfold rateCorrected
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hg0, hg0, hg1, hg1, hg2, hg2]
      norm_num
    have hg : 0 < geom 2 (-9 / 10 : ℝ) := by rw [hg2]; norm_num
    have hmin : 0 < min (rateCorrected 2 2 (-9 / 10 : ℝ)) (geom 2 (-9 / 10 : ℝ)) :=
      lt_min hrate hg
    linarith

/-! ### Part 2: Interpolation inequality and base inequalities (`lemma:nec_cycles_ineqs_dist1`) -/

private lemma norm_sq_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (c : ℝ) :
    ‖u - c • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * c * ⟪u, v⟫ + c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma invGap_nonneg {μ : ℝ} {L : WithTop ℝ} (hμL : (μ : WithTop ℝ) < L) :
    0 ≤ invGap μ L := by
  cases L with
  | top => simp [invGap]
  | coe l =>
    have hlt : μ < l := WithTop.coe_lt_coe.mp hμL
    simp [invGap]; linarith

private lemma interp_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {μ : ℝ} {L : WithTop ℝ} {x y gx gy : E}
    (hμL : (μ : WithTop ℝ) < L) (hc : curvature f μ L)
    (hgx : subgradient f μ x gx) (hgy : subgradient f μ y gy) :
    μ / 2 * ‖x - y‖ ^ 2 + invGap μ L / 2 * ‖gx - gy - μ • (x - y)‖ ^ 2 ≤
      f x - f y - ⟪gy, x - y⟫ := by
  cases L with
  | top =>
    simp only [invGap, zero_div, zero_mul, add_zero]
    have h := hgy x; linarith
  | coe l =>
    have hlt : μ < l := WithTop.coe_lt_coe.mp hμL
    have hgap : 0 < l - μ := sub_pos.mpr hlt
    simp only [invGap]
    -- Upper quadratic bound on h(z) := f(z) - (μ/2) ‖z‖² from convexity of (l/2) ‖z‖² - f(z)
    have hupper : ∀ z : E,
        f z - f x - ⟪gx, z - x⟫ ≤ l / 2 * ‖z - x‖ ^ 2 := by
      intro z
      have hψ : ConvexOn ℝ Set.univ (fun w => l / 2 * ‖w‖ ^ 2 - f w) := hc.2.2 l rfl
      have hforall : ∀ t : ℝ, 0 < t →
          f z - f x - ⟪gx, z - x⟫ - l / 2 * ‖z - x‖ ^ 2 ≤ (l - μ) / 2 * t * ‖z - x‖ ^ 2 := by
        intro t ht
        let w : E := x - t • (z - x)
        have ha : 0 ≤ t / (1 + t) := div_nonneg ht.le (by linarith)
        have hb : 0 ≤ 1 / (1 + t) := div_nonneg (by norm_num) (by linarith)
        have hab : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp [show (1 + t : ℝ) ≠ 0 by linarith]; ring
        have hx_comb : (t / (1 + t)) • z + (1 / (1 + t)) • w = x := by
          dsimp [w]
          rw [smul_sub, smul_smul, show 1 / (1 + t) * t = t / (1 + t) by ring, smul_sub]
          have : (t / (1 + t)) • x + (1 / (1 + t)) • x = x := by rw [← add_smul, hab, one_smul]
          calc (t / (1 + t)) • z + ((1 / (1 + t)) • x - ((t / (1 + t)) • z - (t / (1 + t)) • x))
              = (t / (1 + t)) • x + (1 / (1 + t)) • x := by abel
            _ = x := this
        have hconv := hψ.2 (Set.mem_univ z) (Set.mem_univ w) ha hb hab
        rw [hx_comb] at hconv
        simp only [smul_eq_mul] at hconv
        have hconv' : t * ((l / 2 * ‖x‖ ^ 2 - f x) - (l / 2 * ‖z‖ ^ 2 - f z)) ≤
            (l / 2 * ‖w‖ ^ 2 - f w) - (l / 2 * ‖x‖ ^ 2 - f x) := by
          have := mul_le_mul_of_nonneg_left hconv (show (0 : ℝ) ≤ 1 + t by linarith)
          field_simp [show (1 + t : ℝ) ≠ 0 by linarith] at this
          linarith
        have hsub := hgx w
        have hwx : w - x = -t • (z - x) := by dsimp [w]; module
        rw [hwx, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos ht, mul_pow] at hsub
        have hnz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2 := by
          have := norm_add_sq_real x (z - x); rwa [add_sub_cancel] at this
        have hnw : ‖w‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * ⟪x, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2 := by
          dsimp [w]; exact norm_sq_sub_eq x (z - x) t
        have htineq : t * (f z - f x - ⟪gx, z - x⟫ - l / 2 * ‖z - x‖ ^ 2) ≤
            t * ((l - μ) / 2 * t * ‖z - x‖ ^ 2) := by
          rw [hnz, hnw] at hconv'
          nlinarith [hconv', hsub]
        exact le_of_mul_le_mul_left htineq ht
      by_contra hbad
      push Not at hbad
      let δ := f z - f x - ⟪gx, z - x⟫ - l / 2 * ‖z - x‖ ^ 2
      have hδ : 0 < δ := sub_pos.mpr hbad
      let denom := (l - μ) * ‖z - x‖ ^ 2 + 1
      have hden : 0 < denom := by positivity
      have hle := hforall (δ / denom) (div_pos hδ hden)
      have hlt' : (l - μ) / 2 * (δ / denom) * ‖z - x‖ ^ 2 < δ := by
        have h1 : (l - μ) * ‖z - x‖ ^ 2 < denom := by dsimp [denom]; linarith
        have h2 : (l - μ) / 2 * (δ / denom) * ‖z - x‖ ^ 2 =
            δ * ((l - μ) * ‖z - x‖ ^ 2 / (2 * denom)) := by ring
        rw [h2]
        have hfrac : (l - μ) * ‖z - x‖ ^ 2 / (2 * denom) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith
      dsimp only [δ] at hlt'
      linarith
    let d : E := gx - gy - μ • (x - y)
    let z : E := x - (l - μ)⁻¹ • d
    have hz_x : z - x = -(l - μ)⁻¹ • d := by dsimp [z]; module
    have hz_y : z - y = (x - y) - (l - μ)⁻¹ • d := by dsimp [z]; module
    have hlow : f y + ⟪gy, z - y⟫ + μ / 2 * ‖z - y‖ ^ 2 ≤ f z := hgy z
    have hup : f z ≤ f x + ⟪gx, z - x⟫ + l / 2 * ‖z - x‖ ^ 2 := by
      have := hupper z; linarith
    have hcomb : 0 ≤ f x - f y - ⟪gy, x - y⟫ - μ / 2 * ‖x - y‖ ^ 2 +
        ⟪gx - gy - μ • (x - y), z - x⟫ + (l - μ) / 2 * ‖z - x‖ ^ 2 := by
      have hn : ‖z - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, z - x⟫ + ‖z - x‖ ^ 2 := by
        rw [show z - y = (x - y) + (z - x) by abel, norm_add_sq_real]
      have hi : ⟪gy, z - y⟫ = ⟪gy, x - y⟫ + ⟪gy, z - x⟫ := by
        rw [show z - y = (x - y) + (z - x) by abel, inner_add_right]
      have hd : ⟪gx - gy - μ • (x - y), z - x⟫ = ⟪gx, z - x⟫ - ⟪gy, z - x⟫ - μ * ⟪x - y, z - x⟫ := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
      rw [hn, hi] at hlow
      linarith
    have heval : ⟪d, z - x⟫ + (l - μ) / 2 * ‖z - x‖ ^ 2 = -((l - μ)⁻¹ / 2) * ‖d‖ ^ 2 := by
      rw [hz_x, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, abs_of_pos (inv_pos.mpr hgap)]
      field_simp [hgap.ne']; ring
    linarith

private lemma base_ineqs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → ℝ} {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ} {x0 x1 g10 g11 g21 : E}
    (h1 : (μ₁ : WithTop ℝ) < L₁) (h2 : (μ₂ : WithTop ℝ) < L₂)
    (hc1 : curvature f₁ μ₁ L₁) (hc2 : curvature f₂ μ₂ L₂)
    (sg10 : subgradient f₁ μ₁ x0 g10) (sg11 : subgradient f₁ μ₁ x1 g11)
    (sg20 : subgradient f₂ μ₂ x0 g11) (sg21 : subgradient f₂ μ₂ x1 g21) :
    let F := f₁ - f₂
    let dx := x0 - x1
    let G0 := g10 - g11
    let G1 := g11 - g21
    (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 +
      invGap μ₂ L₂ / 2 * ‖G1 - μ₂ • dx‖ ^ 2 +
      invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx‖ ^ 2 ≤ F x0 - F x1 ∧
    μ₁ * ‖dx‖ ^ 2 + invGap μ₁ L₁ * ‖G0 - μ₁ • dx‖ ^ 2 ≤ ⟪G0, dx⟫ ∧
    μ₂ * ‖dx‖ ^ 2 + invGap μ₂ L₂ * ‖G1 - μ₂ • dx‖ ^ 2 ≤ ⟪G1, dx⟫ ∧
    (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 ≤ F x0 - F x1 ∧
    (0 < μ₁ + μ₂ → x0 ≠ x1 → F x1 < F x0) := by
  intro F dx G0 G1
  have e1 := interp_ineq h1 hc1 sg10 sg11
  have e2 := interp_ineq h1 hc1 sg11 sg10
  have e3 := interp_ineq h2 hc2 sg20 sg21
  have e4 := interp_ineq h2 hc2 sg21 sg20
  have hneg1 : ‖g11 - g10 - μ₁ • (x1 - x0)‖ = ‖G0 - μ₁ • dx‖ := by
    rw [show g11 - g10 - μ₁ • (x1 - x0) = -(G0 - μ₁ • dx) by dsimp [G0, dx]; module, norm_neg]
  have hneg2 : ‖g21 - g11 - μ₂ • (x1 - x0)‖ = ‖G1 - μ₂ • dx‖ := by
    rw [show g21 - g11 - μ₂ • (x1 - x0) = -(G1 - μ₂ • dx) by dsimp [G1, dx]; module, norm_neg]
  have hndx : ‖x1 - x0‖ = ‖dx‖ := by
    rw [show x1 - x0 = -dx by dsimp [dx]; module, norm_neg]
  have hin1 : ⟪g10, x1 - x0⟫ = -⟪g10, dx⟫ := by
    rw [show x1 - x0 = -dx by dsimp [dx]; module, inner_neg_right]
  have hin2 : ⟪g11, x1 - x0⟫ = -⟪g11, dx⟫ := by
    rw [show x1 - x0 = -dx by dsimp [dx]; module, inner_neg_right]
  have hinG0 : ⟪G0, dx⟫ = ⟪g10, dx⟫ - ⟪g11, dx⟫ := by dsimp [G0]; rw [inner_sub_left]
  have hinG1 : ⟪G1, dx⟫ = ⟪g11, dx⟫ - ⟪g21, dx⟫ := by dsimp [G1]; rw [inner_sub_left]
  have hF0 : F x0 = f₁ x0 - f₂ x0 := rfl
  have hF1 : F x1 = f₁ x1 - f₂ x1 := rfl
  rw [hneg1, hndx, hin1] at e2
  rw [hneg2, hndx, hin2] at e4
  have hBk : (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 +
      invGap μ₂ L₂ / 2 * ‖G1 - μ₂ • dx‖ ^ 2 +
      invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx‖ ^ 2 ≤ F x0 - F x1 := by linarith
  have hC1 : μ₁ * ‖dx‖ ^ 2 + invGap μ₁ L₁ * ‖G0 - μ₁ • dx‖ ^ 2 ≤ ⟪G0, dx⟫ := by linarith
  have hC2 : μ₂ * ‖dx‖ ^ 2 + invGap μ₂ L₂ * ‖G1 - μ₂ • dx‖ ^ 2 ≤ ⟪G1, dx⟫ := by linarith
  have hg1 := invGap_nonneg h1
  have hg2 := invGap_nonneg h2
  have hdec : (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 ≤ F x0 - F x1 := by
    have : 0 ≤ invGap μ₂ L₂ / 2 * ‖G1 - μ₂ • dx‖ ^ 2 := by positivity
    have : 0 ≤ invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx‖ ^ 2 := by positivity
    linarith
  have hstrict : 0 < μ₁ + μ₂ → x0 ≠ x1 → F x1 < F x0 := fun hpos hne => by
    have hdp : 0 < ‖dx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    nlinarith
  exact ⟨hBk, hC1, hC2, hdec, hstrict⟩

/-! ### Part 3: The six two-step regime lemmas (`lemma:regime_p1..p6`) -/

private lemma regime_p1_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → ℝ} {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ}
    {x0 x1 x2 g10 g11 g12 : E}
    (h1 : (μ₁ : WithTop ℝ) < L₁) (h2 : (μ₂ : WithTop ℝ) < L₂)
    (hμ1 : 0 < μ₁) (hμ2 : 0 ≤ μ₂) (hle : μ₂ ≤ μ₁) (hL2 : (μ₁ : WithTop ℝ) < L₂)
    (hc1 : curvature f₁ μ₁ L₁) (hc2 : curvature f₂ μ₂ L₂)
    (sg10 : subgradient f₁ μ₁ x0 g10) (sg11 : subgradient f₁ μ₁ x1 g11)
    (sg20 : subgradient f₂ μ₂ x0 g11) (sg21 : subgradient f₂ μ₂ x1 g12)
    (sg12 : subgradient f₁ μ₁ x2 g12) :
    (μ₁ + μ₂) / 2 * ‖x0 - x1‖ ^ 2 +
      (μ₁ - μ₂) * invGap μ₂ L₂ * (μ₁ / 2 * ‖x1 - x2‖ ^ 2 - μ₂ / 2 * ‖x0 - x1‖ ^ 2) ≤
      (f₁ - f₂) x0 - (f₁ - f₂) x1 := by
  have ⟨hBk, _, _, _, _⟩ := base_ineqs h1 h2 hc1 hc2 sg10 sg11 sg20 sg21
  have hg1 := invGap_nonneg h1
  have hg2 := invGap_nonneg h2
  cases L₂ with
  | top =>
    simp only [invGap, zero_mul, mul_zero, add_zero] at hBk ⊢
    have : 0 ≤ invGap μ₁ L₁ / 2 * ‖g10 - g11 - μ₁ • (x0 - x1)‖ ^ 2 := by positivity
    linarith
  | coe l₂ =>
    have hl2 : μ₁ < l₂ := WithTop.coe_lt_coe.mp hL2
    have hgap2 : 0 < l₂ - μ₂ := by linarith
    have hinv2 : invGap μ₂ (l₂ : WithTop ℝ) = (l₂ - μ₂)⁻¹ := rfl
    rw [hinv2] at hBk ⊢
    set dx0 := x0 - x1
    set dx1 := x1 - x2
    set G0 := g10 - g11
    set G1 := g11 - g12
    have e1 := interp_ineq h1 hc1 sg11 sg12
    have e2 := interp_ineq h1 hc1 sg12 sg11
    have hC1 : μ₁ * ‖dx1‖ ^ 2 + invGap μ₁ L₁ * ‖G1 - μ₁ • dx1‖ ^ 2 ≤ ⟪G1, dx1⟫ := by
      have hn : ‖g12 - g11 - μ₁ • (x2 - x1)‖ = ‖G1 - μ₁ • dx1‖ := by
        rw [show g12 - g11 - μ₁ • (x2 - x1) = -(G1 - μ₁ • dx1) by dsimp [G1, dx1]; module, norm_neg]
      have hd : ‖x2 - x1‖ = ‖dx1‖ := by
        rw [show x2 - x1 = -dx1 by dsimp [dx1]; module, norm_neg]
      have hi : ⟪g11, x2 - x1⟫ = -⟪g11, dx1⟫ := by
        rw [show x2 - x1 = -dx1 by dsimp [dx1]; module, inner_neg_right]
      have hiG : ⟪G1, dx1⟫ = ⟪g11, dx1⟫ - ⟪g12, dx1⟫ := by dsimp [G1]; rw [inner_sub_left]
      rw [hn, hd, hi] at e2; linarith
    have hs1 : 0 ≤ invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx0‖ ^ 2 := by positivity
    have hs2 : 0 ≤ μ₂ / (2 * μ₁ * (l₂ - μ₂)) * ‖G1 - μ₁ • dx0‖ ^ 2 := by positivity
    have hs3 : 0 ≤ (μ₁ - μ₂) * (invGap μ₁ L₁ + 1 / (2 * μ₁)) / (l₂ - μ₂) * ‖G1 - μ₁ • dx1‖ ^ 2 := by
      positivity
    have hq1 := norm_sq_sub_eq G1 dx0 μ₂
    have hq2 := norm_sq_sub_eq G1 dx0 μ₁
    have hq3 := norm_sq_sub_eq G1 dx1 μ₁
    have hid :
        (l₂ - μ₂)⁻¹ / 2 * ‖G1 - μ₂ • dx0‖ ^ 2 +
        (μ₁ - μ₂) * (l₂ - μ₂)⁻¹ * (μ₁ * ‖dx1‖ ^ 2 + invGap μ₁ L₁ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) =
        -(μ₁ - μ₂) * (l₂ - μ₂)⁻¹ * (μ₂ / 2 * ‖dx0‖ ^ 2 - μ₁ / 2 * ‖dx1‖ ^ 2) +
        μ₂ / (2 * μ₁ * (l₂ - μ₂)) * ‖G1 - μ₁ • dx0‖ ^ 2 +
        (μ₁ - μ₂) * (invGap μ₁ L₁ + 1 / (2 * μ₁)) / (l₂ - μ₂) * ‖G1 - μ₁ • dx1‖ ^ 2 := by
      rw [hq1, hq2, hq3]
      field_simp [hμ1.ne', hgap2.ne']
      ring
    have hβ1 : 0 ≤ (μ₁ - μ₂) * (l₂ - μ₂)⁻¹ := by positivity
    have hmul : (μ₁ - μ₂) * (l₂ - μ₂)⁻¹ *
        (μ₁ * ‖dx1‖ ^ 2 + invGap μ₁ L₁ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ1 (by linarith)
    linarith

private lemma step_C1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ : E → ℝ} {μ₁ : ℝ} {L₁ : WithTop ℝ} {x1 x2 g11 g12 : E}
    (h1 : (μ₁ : WithTop ℝ) < L₁) (hc1 : curvature f₁ μ₁ L₁)
    (sg11 : subgradient f₁ μ₁ x1 g11) (sg12 : subgradient f₁ μ₁ x2 g12) :
    μ₁ * ‖x1 - x2‖ ^ 2 + invGap μ₁ L₁ * ‖(g11 - g12) - μ₁ • (x1 - x2)‖ ^ 2 ≤
      ⟪g11 - g12, x1 - x2⟫ := by
  have e1 := interp_ineq h1 hc1 sg11 sg12
  have e2 := interp_ineq h1 hc1 sg12 sg11
  have hn : ‖g12 - g11 - μ₁ • (x2 - x1)‖ = ‖(g11 - g12) - μ₁ • (x1 - x2)‖ := by
    rw [show g12 - g11 - μ₁ • (x2 - x1) = -((g11 - g12) - μ₁ • (x1 - x2)) by module, norm_neg]
  have hd : ‖x2 - x1‖ = ‖x1 - x2‖ := by rw [show x2 - x1 = -(x1 - x2) by module, norm_neg]
  have hi : ⟪g11, x2 - x1⟫ = -⟪g11, x1 - x2⟫ := by
    rw [show x2 - x1 = -(x1 - x2) by module, inner_neg_right]
  have hiG : ⟪g11 - g12, x1 - x2⟫ = ⟪g11, x1 - x2⟫ - ⟪g12, x1 - x2⟫ := inner_sub_left _ _ _
  rw [hn, hd, hi] at e2; linarith

/-- Master algebraic combination `B^k + β₁ C_{f₁}^{k+1} + β₂ C_{f₂}^k` for finite `L₂ = ↑l₂`. -/
private lemma combo_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → ℝ} {μ₁ μ₂ l₂ β₁ β₂ α : ℝ} {L₁ : WithTop ℝ}
    {x0 x1 x2 g10 g11 g12 : E}
    (h1 : (μ₁ : WithTop ℝ) < L₁) (h2 : μ₂ < l₂) (hμ1 : 0 < μ₁)
    (hβ1 : 0 ≤ β₁) (hβ2 : 0 ≤ β₂)
    (hc1 : curvature f₁ μ₁ L₁) (hc2 : curvature f₂ μ₂ (l₂ : WithTop ℝ))
    (sg10 : subgradient f₁ μ₁ x0 g10) (sg11 : subgradient f₁ μ₁ x1 g11)
    (sg20 : subgradient f₂ μ₂ x0 g11) (sg21 : subgradient f₂ μ₂ x1 g12)
    (sg12 : subgradient f₁ μ₁ x2 g12)
    (hcoeff_G : 0 ≤ (l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹ - β₁ / (2 * μ₁))
    (hcross_id : -μ₂ * (l₂ - μ₂)⁻¹ + β₂ * (-1 - 2 * μ₂ * (l₂ - μ₂)⁻¹) =
      -2 * α * ((l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹ - β₁ / (2 * μ₁))) :
    let c0 := (μ₁ + μ₂) / 2 + β₂ * μ₂ +
      ((l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
      α ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹ - β₁ / (2 * μ₁))
    let c1 := β₁ * μ₁ / 2
    c0 * ‖x0 - x1‖ ^ 2 + c1 * ‖x1 - x2‖ ^ 2 ≤ (f₁ - f₂) x0 - (f₁ - f₂) x1 := by
  intro c0 c1
  have h2' : (μ₂ : WithTop ℝ) < (l₂ : WithTop ℝ) := WithTop.coe_lt_coe.mpr h2
  have ⟨hBk, _, hC2, _, _⟩ := base_ineqs h1 h2' hc1 hc2 sg10 sg11 sg20 sg21
  have hC1 := step_C1 h1 hc1 sg11 sg12
  have hinv2 : invGap μ₂ (l₂ : WithTop ℝ) = (l₂ - μ₂)⁻¹ := rfl
  rw [hinv2] at hBk hC2
  set dx0 := x0 - x1
  set dx1 := x1 - x2
  set G0 := g10 - g11
  set G1 := g11 - g12
  have hg1 := invGap_nonneg h1
  have hs0 : 0 ≤ invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx0‖ ^ 2 := by positivity
  have hs1 : 0 ≤ β₁ * (invGap μ₁ L₁ + 1 / (2 * μ₁)) * ‖G1 - μ₁ • dx1‖ ^ 2 := by positivity
  set κ := (l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹ - β₁ / (2 * μ₁)
  have hs2 : 0 ≤ κ * ‖G1 - α • dx0‖ ^ 2 := by positivity
  have hm1 : β₁ * (μ₁ * ‖dx1‖ ^ 2 + invGap μ₁ L₁ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ1 (by linarith)
  have hm2 : β₂ * (μ₂ * ‖dx0‖ ^ 2 + (l₂ - μ₂)⁻¹ * ‖G1 - μ₂ • dx0‖ ^ 2 - ⟪G1, dx0⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ2 (by linarith)
  have hq0 := norm_sq_sub_eq G1 dx0 μ₂
  have hqa := norm_sq_sub_eq G1 dx0 α
  have hq1 := norm_sq_sub_eq G1 dx1 μ₁
  have hid :
      (μ₁ + μ₂) / 2 * ‖dx0‖ ^ 2 + (l₂ - μ₂)⁻¹ / 2 * ‖G1 - μ₂ • dx0‖ ^ 2 +
      β₁ * (μ₁ * ‖dx1‖ ^ 2 + invGap μ₁ L₁ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) +
      β₂ * (μ₂ * ‖dx0‖ ^ 2 + (l₂ - μ₂)⁻¹ * ‖G1 - μ₂ • dx0‖ ^ 2 - ⟪G1, dx0⟫) =
      c0 * ‖dx0‖ ^ 2 + c1 * ‖dx1‖ ^ 2 +
      β₁ * (invGap μ₁ L₁ + 1 / (2 * μ₁)) * ‖G1 - μ₁ • dx1‖ ^ 2 +
      κ * ‖G1 - α • dx0‖ ^ 2 := by
    rw [hq0, hqa, hq1]
    have hG_coeff : (l₂ - μ₂)⁻¹ / 2 + β₂ * (l₂ - μ₂)⁻¹ - β₁ / (2 * μ₁) = κ := rfl
    dsimp [c0, c1]
    have hmi : μ₁ * μ₁⁻¹ = 1 := mul_inv_cancel₀ hμ1.ne'
    linear_combination hcross_id * ⟪G1, dx0⟫ + (β₁ * ⟪G1, dx1⟫ - β₁ * μ₁ / 2 * ‖dx1‖ ^ 2) * hmi
  linarith

/-- Symmetric `p₂`/`p₆` step obtained by swapping `f₁ ↔ f₂` and reversing `(x0, x1, x2) ↦ (x2, x1, x0)`. -/
private lemma combo_ineq_rev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → ℝ} {μ₁ μ₂ l₁ β₁ β₂ α : ℝ} {L₂ : WithTop ℝ}
    {x0 x1 x2 g11 g12 g22 : E}
    (h1 : μ₁ < l₁) (h2 : (μ₂ : WithTop ℝ) < L₂) (hμ2 : 0 < μ₂)
    (hβ1 : 0 ≤ β₁) (hβ2 : 0 ≤ β₂)
    (hc1 : curvature f₁ μ₁ (l₁ : WithTop ℝ)) (hc2 : curvature f₂ μ₂ L₂)
    (sg21 : subgradient f₂ μ₂ x1 g12) (sg22 : subgradient f₂ μ₂ x2 g22)
    (sg11 : subgradient f₁ μ₁ x1 g11) (sg12 : subgradient f₁ μ₁ x2 g12)
    (sg20 : subgradient f₂ μ₂ x0 g11)
    (hcoeff_G : 0 ≤ (l₁ - μ₁)⁻¹ / 2 + β₁ * (l₁ - μ₁)⁻¹ - β₂ / (2 * μ₂))
    (hcross_id : -μ₁ * (l₁ - μ₁)⁻¹ + β₁ * (-1 - 2 * μ₁ * (l₁ - μ₁)⁻¹) =
      -2 * α * ((l₁ - μ₁)⁻¹ / 2 + β₁ * (l₁ - μ₁)⁻¹ - β₂ / (2 * μ₂))) :
    let c0 := (μ₂ + μ₁) / 2 + β₁ * μ₁ +
      ((l₁ - μ₁)⁻¹ / 2 + β₁ * (l₁ - μ₁)⁻¹) * μ₁ ^ 2 -
      α ^ 2 * ((l₁ - μ₁)⁻¹ / 2 + β₁ * (l₁ - μ₁)⁻¹ - β₂ / (2 * μ₂))
    let c1 := β₂ * μ₂ / 2
    c0 * ‖x1 - x2‖ ^ 2 + c1 * ‖x0 - x1‖ ^ 2 ≤ (f₁ - f₂) x1 - (f₁ - f₂) x2 := by
  intro c0 c1
  -- Swap f₁ ↦ -f₂? No, directly use `base_ineqs` on (f₁, f₂, x1, x2) and `step_C1` on (f₂, x0, x1)!
  -- Specifically, `base_ineqs` gives `B^{k+1}` with `G^{k+1} = g11 - g12`, `G^{k+2} = g12 - g22`;
  -- and `step_C1` on `f₂` at `(x0, x1)` gives `C_{f₂}^k` with `g11 - g12 = G^{k+1}`!
  have h1' : (μ₁ : WithTop ℝ) < (l₁ : WithTop ℝ) := WithTop.coe_lt_coe.mpr h1
  have ⟨hBk, hC1, _, _, _⟩ := base_ineqs h1' h2 hc1 hc2 sg11 sg12 sg21 sg22
  have hC2 := step_C1 h2 hc2 sg20 sg21
  have hinv1 : invGap μ₁ (l₁ : WithTop ℝ) = (l₁ - μ₁)⁻¹ := rfl
  rw [hinv1] at hBk hC1
  set dx1 := x1 - x2
  set dx0 := x0 - x1
  set G1 := g11 - g12
  set G2 := g12 - g22
  have hg2 := invGap_nonneg h2
  have hs0 : 0 ≤ invGap μ₂ L₂ / 2 * ‖G2 - μ₂ • dx1‖ ^ 2 := by positivity
  have hs1 : 0 ≤ β₂ * (invGap μ₂ L₂ + 1 / (2 * μ₂)) * ‖G1 - μ₂ • dx0‖ ^ 2 := by positivity
  set κ := (l₁ - μ₁)⁻¹ / 2 + β₁ * (l₁ - μ₁)⁻¹ - β₂ / (2 * μ₂)
  have hs2 : 0 ≤ κ * ‖G1 - α • dx1‖ ^ 2 := by positivity
  have hm1 : β₁ * (μ₁ * ‖dx1‖ ^ 2 + (l₁ - μ₁)⁻¹ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ1 (by linarith)
  have hm2 : β₂ * (μ₂ * ‖dx0‖ ^ 2 + invGap μ₂ L₂ * ‖G1 - μ₂ • dx0‖ ^ 2 - ⟪G1, dx0⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ2 (by linarith)
  have hq0 := norm_sq_sub_eq G1 dx1 μ₁
  have hqa := norm_sq_sub_eq G1 dx1 α
  have hq1 := norm_sq_sub_eq G1 dx0 μ₂
  have hid :
      (μ₁ + μ₂) / 2 * ‖dx1‖ ^ 2 + (l₁ - μ₁)⁻¹ / 2 * ‖G1 - μ₁ • dx1‖ ^ 2 +
      β₁ * (μ₁ * ‖dx1‖ ^ 2 + (l₁ - μ₁)⁻¹ * ‖G1 - μ₁ • dx1‖ ^ 2 - ⟪G1, dx1⟫) +
      β₂ * (μ₂ * ‖dx0‖ ^ 2 + invGap μ₂ L₂ * ‖G1 - μ₂ • dx0‖ ^ 2 - ⟪G1, dx0⟫) =
      c0 * ‖dx1‖ ^ 2 + c1 * ‖dx0‖ ^ 2 +
      β₂ * (invGap μ₂ L₂ + 1 / (2 * μ₂)) * ‖G1 - μ₂ • dx0‖ ^ 2 +
      κ * ‖G1 - α • dx1‖ ^ 2 := by
    rw [hq0, hqa, hq1]
    dsimp [c0, c1]
    have hmi : μ₂ * μ₂⁻¹ = 1 := mul_inv_cancel₀ hμ2.ne'
    linear_combination hcross_id * ⟪G1, dx1⟫ + (β₂ * ⟪G1, dx0⟫ - β₂ * μ₂ / 2 * ‖dx0‖ ^ 2) * hmi
  linarith

/-! ### Part 4: Helper for extracting DCA subgradients and telescoping -/

private lemma dca_extract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → ℝ} {μ₁ μ₂ : ℝ} {N : ℕ} {x : Fin (N + 2) → E}
    (hd : dca f₁ f₂ μ₁ μ₂ x) :
    ∃ g : Fin (N + 2) → E,
      (∀ i : Fin (N + 2), subgradient f₁ μ₁ (x i) (g i)) ∧
      (∀ k : Fin (N + 1), subgradient f₂ μ₂ (x k.castSucc) (g k.succ)) := by
  obtain ⟨g0, hg0⟩ := hd.1
  choose gstep hstep1 hstep2 using hd.2
  let g : Fin (N + 2) → E := Fin.cons g0 gstep
  refine ⟨g, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [g] using hg0
    · intro k; simpa [g] using hstep2 k
  · intro k; simpa [g] using hstep1 k

private lemma gap_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) {N : ℕ} (x : Fin (N + 2) → E) :
    ∑ k : Fin (N + 1), (F (x k.castSucc) - F (x k.succ)) = F (x 0) - F (x (Fin.last (N + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => x i.castSucc)
    rw [show (∑ i : Fin (N + 1), (F (x i.castSucc.castSucc) - F (x i.castSucc.succ))) =
      F (x 0) - F (x (Fin.last (N + 1)).castSucc) by exact this]
    simp

private lemma bestStep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin (N + 2) → E) (k : Fin (N + 1)) :
    bestStep x ≤ ‖x k.castSucc - x k.succ‖ ^ 2 :=
  Finset.inf'_le _ (Finset.mem_univ k)

private lemma div_le_of_mul_le {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c := by
  rwa [le_div_iff₀' hc]

/-! ### Part 5: Theorem 1 (`thm:dca_rates_N_steps`) -/

private lemma geom_succ (k : ℕ) (z : ℝ) :
    geom (k + 1) z = geom k z + (z ^ (2 * k + 1))⁻¹ + (z ^ (2 * k + 2))⁻¹ := by
  unfold geom
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, add_assoc]

private lemma geom_mul_sq_shift (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    z ^ 2 * geom (k + 1) z = z + 1 + geom k z := by
  induction k with
  | zero =>
    rw [geom_succ, show geom 0 z = 0 by simp [geom]]
    field_simp [hz]; ring
  | succ k ih =>
    rw [geom_succ (k + 1), mul_add, mul_add, ih, geom_succ k]
    field_simp [hz]; ring

private lemma geom_pos_of_pos (k : ℕ) {z : ℝ} (hz : 0 < z) (hk : 1 ≤ k) :
    0 < geom k z := by
  cases k with
  | zero => omega
  | succ k' =>
    induction k' with
    | zero => rw [geom_succ, show geom 0 z = 0 by simp [geom]]; positivity
    | succ k' ih =>
      rw [geom_succ]
      have hih : 0 < geom (k' + 1) z := ih (by omega)
      positivity

private lemma geom_mono_neg (k : ℕ) {z : ℝ} (hz0 : z < 0) (hz1 : -1 < z) :
    geom k z ≤ geom (k + 1) z := by
  rw [geom_succ]
  have hterm : (z ^ (2 * k + 1))⁻¹ + (z ^ (2 * k + 2))⁻¹ = (z + 1) / z ^ (2 * k + 2) := by
    have hne : z ≠ 0 := hz0.ne
    have hpow : z ^ (2 * k + 2) = z ^ (2 * k + 1) * z := by ring
    field_simp [hne]; rw [hpow]; ring
  have hp : 0 < z ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hz0.ne) _
  linarith [div_nonneg (by linarith : 0 ≤ z + 1) hp.le]

private lemma geom_one_neg_pos {z : ℝ} (hz0 : z < 0) (hz1 : -1 < z) : 0 < geom 1 z := by
  have := geom_mono_neg 0 hz0 hz1
  have h0 : geom 0 z = 0 := by simp [geom]
  have h1 : geom 1 z = (z + 1) / z ^ 2 := by
    rw [geom_succ, h0]; field_simp [hz0.ne]; ring
  rw [h1]; exact div_pos (by linarith) (sq_pos_of_ne_zero hz0.ne)

private lemma geom_le_of_le_neg {a b : ℕ} (hab : a ≤ b) {z : ℝ} (hz0 : z < 0) (hz1 : -1 < z) :
    geom a z ≤ geom b z := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h).trans (geom_mono_neg b hz0 hz1)
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

private lemma geom_le_of_le_pos {a b : ℕ} (hab : a ≤ b) {z : ℝ} (hz : 0 < z) :
    geom a z ≤ geom b z := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h).trans (by rw [geom_succ]; linarith [show 0 ≤ (z ^ (2 * b + 1))⁻¹ + (z ^ (2 * b + 2))⁻¹ by positivity])
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

private lemma thm_dca_rates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ)
    {N : ℕ} (x : Fin (N + 2) → E)
    (hN : 1 ≤ N) (hsum : 0 < μ₁ + μ₂)
    (hass : assumptions f₁ f₂ μ₁ μ₂ L₁ L₂) (hd : dca f₁ f₂ μ₁ μ₂ x) :
    let F := f₁ - f₂
    let gap := F (x 0) - F (x (Fin.last (N + 1)))
    (μ₂ ≤ μ₁ → 0 ≤ μ₂ → (μ₁ : WithTop ℝ) < L₂ →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p1 μ₁ μ₂ L₂ * N)) ∧
    (μ₁ ≤ μ₂ → 0 ≤ μ₁ → (μ₂ : WithTop ℝ) < L₁ →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p2 μ₁ μ₂ L₁ * N)) ∧
    (∀ l₂ : ℝ, L₂ = l₂ → μ₁ < l₂ → 0 < μ₁ → μ₂ < 0 → -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂ →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p3 μ₁ μ₂ l₂ * N)) ∧
    (∀ l₂ : ℝ, L₂ = l₂ → 0 ≤ l₂ → l₂ ≤ μ₁ → -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂ → μ₂ < l₂ →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p4 μ₁ l₂ * N)) ∧
    (∀ l₂ : ℝ, L₂ = l₂ → μ₂ < 0 → 0 < μ₁ → μ₂ ≤ -l₂ * μ₁ / (l₂ + μ₁) →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p5 μ₁ μ₂ * N)) ∧
    (∀ l₁ : ℝ, L₁ = l₁ → 0 ≤ μ₁ → μ₁ ≤ μ₂ → 0 < l₁ → l₁ ≤ μ₂ →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p6 μ₂ l₁ * N)) := by
  intro F gap
  rcases hass with ⟨_, h1, h2, hcurv1, hcurv2, _, hdom, _, _⟩
  obtain ⟨g, hg1, hg2⟩ := dca_extract hd
  obtain ⟨g2last, hg2last⟩ := hdom (x (Fin.last (N + 1))) ⟨g (Fin.last (N + 1)), hg1 (Fin.last (N + 1))⟩
  have hB : ∀ k : Fin (N + 1), (μ₁ + μ₂) / 2 * ‖x k.castSucc - x k.succ‖ ^ 2 ≤ F (x k.castSucc) - F (x k.succ) := by
    intro k
    have hg2s : ∃ gx, subgradient f₂ μ₂ (x k.succ) gx := by
      refine Fin.lastCases ?_ (fun j => ⟨g j.succ.succ, ?_⟩) k
      · exact ⟨g2last, hg2last⟩
      · simpa using hg2 j.succ
    obtain ⟨gx, hgx⟩ := hg2s
    exact (base_ineqs h1 h2 hcurv1 hcurv2 (hg1 k.castSucc) (hg1 k.succ) (hg2 k) hgx).2.2.2.1
  have hsum_step : ∀ (c0 c1 : ℝ), 0 ≤ c0 → 0 ≤ c1 →
      (∀ k : Fin N, c0 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 +
        c1 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 ≤ F (x k.castSucc.castSucc) - F (x k.castSucc.succ)) →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + 2 * (c0 + c1) * N) := by
    intro c0 c1 hc0 hc1 hstep
    have hden : 0 < μ₁ + μ₂ + 2 * (c0 + c1) * N := by positivity
    apply div_le_of_mul_le hden
    have hS1 : (∑ k : Fin N, (F (x k.castSucc.castSucc) - F (x k.castSucc.succ))) +
        (F (x (Fin.last N).castSucc) - F (x (Fin.last N).succ)) = gap := by
      have := gap_sum F x
      rw [Fin.sum_univ_castSucc] at this
      exact this
    have hlow : (∑ k : Fin N, (c0 + c1) * bestStep x) ≤
        ∑ k : Fin N, (F (x k.castSucc.castSucc) - F (x k.castSucc.succ)) :=
      Finset.sum_le_sum fun k _ => by
        have hb0 := bestStep_le x k.castSucc
        have hb1 := bestStep_le x k.succ
        rw [show k.succ.castSucc = k.castSucc.succ by ext; simp] at hb1
        have := hstep k
        nlinarith
    have hBN : (μ₁ + μ₂) / 2 * bestStep x ≤ F (x (Fin.last N).castSucc) - F (x (Fin.last N).succ) := by
      have hb := bestStep_le x (Fin.last N)
      have := hB (Fin.last N)
      nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
    linarith
  have hsum_step_rev : ∀ (c0 c1 : ℝ), 0 ≤ c0 → 0 ≤ c1 →
      (∀ k : Fin N, c0 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 +
        c1 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 ≤ F (x k.castSucc.succ) - F (x k.succ.succ)) →
      1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + 2 * (c0 + c1) * N) := by
    intro c0 c1 hc0 hc1 hstep
    have hden : 0 < μ₁ + μ₂ + 2 * (c0 + c1) * N := by positivity
    apply div_le_of_mul_le hden
    have hS1 : (F (x 0) - F (x 1)) +
        ∑ k : Fin N, (F (x k.castSucc.succ) - F (x k.succ.succ)) = gap := by
      have := gap_sum F x
      rw [Fin.sum_univ_succ] at this
      simpa using this
    have hlow : (∑ k : Fin N, (c0 + c1) * bestStep x) ≤
        ∑ k : Fin N, (F (x k.castSucc.succ) - F (x k.succ.succ)) :=
      Finset.sum_le_sum fun k _ => by
        have hb0 := bestStep_le x k.castSucc
        have hb1 := bestStep_le x k.succ
        rw [show k.succ.castSucc = k.castSucc.succ by ext; simp] at hb1
        have := hstep k
        nlinarith
    have hB0 : (μ₁ + μ₂) / 2 * bestStep x ≤ F (x 0) - F (x 1) := by
      have hb := bestStep_le x 0
      have := hB 0
      simpa using (by nlinarith : (μ₁ + μ₂) / 2 * bestStep x ≤ F (x (0 : Fin (N + 1)).castSucc) - F (x (0 : Fin (N + 1)).succ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
    linarith
  have hget2 : ∀ k : Fin N, ∃ gx, subgradient f₂ μ₂ (x k.succ.succ) gx := fun k => by
    obtain ⟨gx, hgx⟩ := hdom (x k.succ.succ) ⟨g k.succ.succ, hg1 k.succ.succ⟩
    exact ⟨gx, hgx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (p1)
    intro hle hμ2 hL2
    have hμ1 : 0 < μ₁ := by linarith
    cases L₂ with
    | top =>
      have hp1_eq : p1 μ₁ μ₂ ⊤ = μ₁ + μ₂ := by simp [p1, invGap]
      rw [hp1_eq]
      exact hsum_step ((μ₁ + μ₂) / 2) 0 (by linarith) le_rfl (fun k => by
        simp only [zero_mul, add_zero]; exact hB k.castSucc) |> fun h => by
        convert h using 2; ring
    | coe l₂ =>
      have hl2 : μ₁ < l₂ := WithTop.coe_lt_coe.mp hL2
      have hgap2 : 0 < l₂ - μ₂ := by linarith
      let c0 := (μ₁ + μ₂ * (l₂ - μ₁) / (l₂ - μ₂)) / 2
      let c1 := μ₁ * (μ₁ - μ₂) / (2 * (l₂ - μ₂))
      have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
      have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
      have heq : 2 * (c0 + c1) = p1 μ₁ μ₂ (l₂ : WithTop ℝ) := by
        dsimp [c0, c1, p1, invGap]; field_simp [hgap2.ne']; ring
      rw [← heq]
      refine hsum_step c0 c1 hc0 hc1 fun k => ?_
      have hst := regime_p1_step h1 h2 hμ1 hμ2 hle hL2 hcurv1 hcurv2
        (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
        (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ)
      rw [show invGap μ₂ (l₂ : WithTop ℝ) = (l₂ - μ₂)⁻¹ from rfl] at hst
      have hcoef : (μ₁ + μ₂) / 2 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 +
          (μ₁ - μ₂) * (l₂ - μ₂)⁻¹ * (μ₁ / 2 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 -
            μ₂ / 2 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2) =
          c0 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 +
          c1 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 := by
        dsimp [c0, c1]; field_simp [hgap2.ne']; ring
      linarith
  · -- (p2)
    intro hle hμ1 hL1
    have hμ2 : 0 < μ₂ := by linarith
    cases L₁ with
    | top =>
      have hp2_eq : p2 μ₁ μ₂ ⊤ = μ₁ + μ₂ := by simp [p2, invGap]
      rw [hp2_eq]
      exact hsum_step_rev ((μ₁ + μ₂) / 2) 0 (by linarith) le_rfl (fun k => by
        simp only [zero_mul, add_zero]; exact hB k.succ) |> fun h => by
        convert h using 2; ring
    | coe l₁ =>
      have hl1 : μ₂ < l₁ := WithTop.coe_lt_coe.mp hL1
      have hgap1 : 0 < l₁ - μ₁ := by linarith
      let c0 := (μ₂ + μ₁ * (l₁ - μ₂) / (l₁ - μ₁)) / 2
      let c1 := μ₂ * (μ₂ - μ₁) / (2 * (l₁ - μ₁))
      have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
      have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
      have heq : 2 * (c0 + c1) = p2 μ₁ μ₂ (l₁ : WithTop ℝ) := by
        dsimp [c0, c1, p2, invGap]; field_simp [hgap1.ne']; ring
      rw [← heq]
      refine hsum_step_rev c0 c1 hc0 hc1 fun k => ?_
      obtain ⟨g22, hg22⟩ := hget2 k
      have hβ2 : 0 ≤ (μ₂ - μ₁) / (l₁ - μ₁) := div_nonneg (by linarith) hgap1.le
      have hst := combo_ineq_rev (l₁ := l₁) (β₁ := 0) (β₂ := (μ₂ - μ₁) / (l₁ - μ₁)) (α := μ₂)
        (by linarith) h2 hμ2 le_rfl hβ2 hcurv1 hcurv2
        (hg2 k.succ) hg22 (hg1 k.castSucc.succ) (hg1 k.succ.succ) (hg2 k.castSucc)
        (by field_simp [hgap1.ne']; linarith)
        (by field_simp [hgap1.ne']; ring)
      have hc0_eq : (μ₂ + μ₁) / 2 + 0 * μ₁ +
          ((l₁ - μ₁)⁻¹ / 2 + 0 * (l₁ - μ₁)⁻¹) * μ₁ ^ 2 -
          μ₂ ^ 2 * ((l₁ - μ₁)⁻¹ / 2 + 0 * (l₁ - μ₁)⁻¹ - (μ₂ - μ₁) / (l₁ - μ₁) / (2 * μ₂)) = c0 := by
        dsimp [c0]; field_simp [hgap1.ne', hμ2.ne']; ring
      have hc1_eq : (μ₂ - μ₁) / (l₁ - μ₁) * μ₂ / 2 = c1 := by
        dsimp [c1]; field_simp [hgap1.ne']
      dsimp only at hst
      rw [hc0_eq, hc1_eq, show k.succ.castSucc = k.castSucc.succ by ext; simp] at hst
      exact hst
  · -- (p3)
    intro l₂ hl2_eq hlt hμ1 hμ2 hthr
    subst hl2_eq
    have hl2_pos : 0 < l₂ := by linarith
    have hl2_mu2 : 0 < l₂ + μ₂ := by
      have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
      nlinarith
    have hgap2 : 0 < l₂ - μ₂ := by linarith
    let c0 := (μ₁ + l₂ * μ₂ / (l₂ + μ₂)) / 2
    let c1 := μ₁ ^ 2 / (2 * (l₂ + μ₂))
    have hc0 : 0 ≤ c0 := by
      dsimp [c0]
      have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
      have hnum : 0 ≤ μ₁ * (l₂ + μ₂) + l₂ * μ₂ := by linarith
      have : μ₁ + l₂ * μ₂ / (l₂ + μ₂) = (μ₁ * (l₂ + μ₂) + l₂ * μ₂) / (l₂ + μ₂) := by
        field_simp [hl2_mu2.ne']
      rw [this]; exact div_nonneg (div_nonneg hnum hl2_mu2.le) (by norm_num)
    have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
    have heq : 2 * (c0 + c1) = p3 μ₁ μ₂ l₂ := by
      dsimp [c0, c1, p3]; field_simp [hl2_mu2.ne']; ring
    rw [← heq]
    refine hsum_step c0 c1 hc0 hc1 fun k => ?_
    have hst := combo_ineq (l₂ := l₂) (β₁ := μ₁ / (l₂ + μ₂)) (β₂ := -μ₂ / (l₂ + μ₂)) (α := μ₁)
      h1 (WithTop.coe_lt_coe.mp h2) hμ1
      (div_nonneg hμ1.le hl2_mu2.le) (div_nonneg (by linarith) hl2_mu2.le)
      hcurv1 hcurv2 (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
      (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ)
      (by field_simp [hgap2.ne', hl2_mu2.ne', hμ1.ne']; linarith)
      (by field_simp [hgap2.ne', hl2_mu2.ne', hμ1.ne']; ring)
    have hc0_eq : (μ₁ + μ₂) / 2 + -μ₂ / (l₂ + μ₂) * μ₂ +
        ((l₂ - μ₂)⁻¹ / 2 + -μ₂ / (l₂ + μ₂) * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
        μ₁ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + -μ₂ / (l₂ + μ₂) * (l₂ - μ₂)⁻¹ - μ₁ / (l₂ + μ₂) / (2 * μ₁)) = c0 := by
      dsimp [c0]; field_simp [hgap2.ne', hl2_mu2.ne', hμ1.ne']; ring
    have hc1_eq : μ₁ / (l₂ + μ₂) * μ₁ / 2 = c1 := by dsimp [c1]; field_simp [hl2_mu2.ne']
    dsimp only at hst
    rw [hc0_eq, hc1_eq] at hst
    exact hst
  · -- (p4)
    intro l₂ hl2_eq hl2_nn hl2_le hthr hμ2_lt
    subst hl2_eq
    have hl2_pos : 0 < l₂ := by
      by_contra h0; push Not at h0
      have : l₂ = 0 := by linarith
      subst this; simp at hthr; linarith
    have hμ1 : 0 < μ₁ := by linarith
    have hgap2 : 0 < l₂ - μ₂ := by linarith
    let c1 := p4 μ₁ l₂ / 2
    have hc1 : 0 ≤ c1 := by dsimp [c1, p4]; positivity
    have heq : 2 * (0 + c1) = p4 μ₁ l₂ := by dsimp [c1]; ring
    rw [← heq]
    refine hsum_step 0 c1 le_rfl hc1 fun k => ?_
    have hT1 : 0 ≤ (l₂ + μ₂) * μ₁ * (l₂ + μ₁) - l₂ ^ 2 * μ₁ := by
      have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
      nlinarith
    have hκ : 0 ≤ (l₂ - μ₂)⁻¹ / 2 + μ₁ / l₂ * (l₂ - μ₂)⁻¹ -
        μ₁ * (μ₁ + l₂) / l₂ ^ 2 / (2 * μ₁) := by
      have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
      have hnum : 0 ≤ (l₂ + μ₂) * (l₂ + μ₁) - l₂ ^ 2 := by nlinarith
      have heqκ : (l₂ - μ₂)⁻¹ / 2 + μ₁ / l₂ * (l₂ - μ₂)⁻¹ -
          μ₁ * (μ₁ + l₂) / l₂ ^ 2 / (2 * μ₁) =
          ((l₂ + μ₂) * (l₂ + μ₁) - l₂ ^ 2) / (2 * l₂ ^ 2 * (l₂ - μ₂)) := by
        field_simp [hgap2.ne', hl2_pos.ne', hμ1.ne']; ring
      rw [heqκ]; exact div_nonneg hnum (by positivity)
    have hst := combo_ineq (l₂ := l₂) (β₁ := μ₁ * (μ₁ + l₂) / l₂ ^ 2) (β₂ := μ₁ / l₂) (α := l₂)
      h1 hμ2_lt hμ1 (by positivity) (by positivity)
      hcurv1 hcurv2 (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
      (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ) hκ
      (by field_simp [hgap2.ne', hl2_pos.ne', hμ1.ne']; ring)
    have hc0_eq : (μ₁ + μ₂) / 2 + μ₁ / l₂ * μ₂ +
        ((l₂ - μ₂)⁻¹ / 2 + μ₁ / l₂ * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
        l₂ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + μ₁ / l₂ * (l₂ - μ₂)⁻¹ -
          μ₁ * (μ₁ + l₂) / l₂ ^ 2 / (2 * μ₁)) = 0 := by
      field_simp [hgap2.ne', hl2_pos.ne', hμ1.ne']; ring
    have hc1_eq : μ₁ * (μ₁ + l₂) / l₂ ^ 2 * μ₁ / 2 = c1 := by dsimp [c1, p4]; ring
    dsimp only at hst
    rw [hc0_eq, hc1_eq] at hst
    exact hst
  · -- (p5)
    intro l₂ hl2_eq hμ2 hμ1 hthr
    subst hl2_eq
    have hμ2_lt : μ₂ < l₂ := WithTop.coe_lt_coe.mp h2
    have hgap2 : 0 < l₂ - μ₂ := by linarith
    have hl2_mu1 : 0 < l₂ + μ₁ := by linarith
    let c1 := p5 μ₁ μ₂ / 2
    have hc1 : 0 ≤ c1 := by dsimp [c1, p5]; exact div_nonneg (div_nonneg (by positivity) (sq_nonneg μ₂)) (by norm_num)
    have heq : 2 * (0 + c1) = p5 μ₁ μ₂ := by dsimp [c1]; ring
    rw [← heq]
    refine hsum_step 0 c1 le_rfl hc1 fun k => ?_
    have hκ : 0 ≤ (l₂ - μ₂)⁻¹ / 2 + (μ₁ + μ₂) / (-μ₂) * (l₂ - μ₂)⁻¹ -
        μ₁ * (μ₁ + μ₂) / μ₂ ^ 2 / (2 * μ₁) := by
      have h1' : μ₂ * (l₂ + μ₁) ≤ -l₂ * μ₁ := (le_div_iff₀ hl2_mu1).mp hthr
      have hnum : 0 ≤ -μ₂ * (l₂ + μ₁) - l₂ * μ₁ := by linarith
      have heqκ' : (l₂ - μ₂)⁻¹ / 2 + (μ₁ + μ₂) / (-μ₂) * (l₂ - μ₂)⁻¹ -
          μ₁ * (μ₁ + μ₂) / μ₂ ^ 2 / (2 * μ₁) =
          (μ₂ ^ 2 - (l₂ + μ₂) * (μ₁ + μ₂)) / (2 * μ₂ ^ 2 * (l₂ - μ₂)) := by
        field_simp [hgap2.ne', hμ2.ne, hμ1.ne']; ring
      rw [heqκ']
      have hnum' : 0 ≤ μ₂ ^ 2 - (l₂ + μ₂) * (μ₁ + μ₂) := by linarith
      exact div_nonneg hnum' (by positivity)
    have hst := combo_ineq (l₂ := l₂)
      (β₁ := μ₁ * (μ₁ + μ₂) / μ₂ ^ 2) (β₂ := (μ₁ + μ₂) / (-μ₂)) (α := μ₂)
      h1 hμ2_lt hμ1
      (div_nonneg (by positivity) (sq_nonneg μ₂))
      (div_nonneg hsum.le (by linarith))
      hcurv1 hcurv2 (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
      (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ) hκ
      (by field_simp [hgap2.ne', hμ2.ne, hμ1.ne']; ring)
    have hc0_eq : (μ₁ + μ₂) / 2 + (μ₁ + μ₂) / (-μ₂) * μ₂ +
        ((l₂ - μ₂)⁻¹ / 2 + (μ₁ + μ₂) / (-μ₂) * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
        μ₂ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + (μ₁ + μ₂) / (-μ₂) * (l₂ - μ₂)⁻¹ -
          μ₁ * (μ₁ + μ₂) / μ₂ ^ 2 / (2 * μ₁)) = 0 := by
      field_simp [hgap2.ne', hμ2.ne, hμ1.ne']; ring
    have hc1_eq : μ₁ * (μ₁ + μ₂) / μ₂ ^ 2 * μ₁ / 2 = c1 := by dsimp [c1, p5]; ring
    dsimp only at hst
    rw [hc0_eq, hc1_eq] at hst
    exact hst
  · -- (p6)
    intro l₁ hl1_eq hμ1 hle hl1_pos hl1_le
    subst hl1_eq
    have hμ2 : 0 < μ₂ := by linarith
    have hμ1_lt : μ₁ < l₁ := WithTop.coe_lt_coe.mp h1
    have hgap1 : 0 < l₁ - μ₁ := by linarith
    let c1 := p6 μ₂ l₁ / 2
    have hc1 : 0 ≤ c1 := by dsimp [c1, p6]; positivity
    have heq : 2 * (0 + c1) = p6 μ₂ l₁ := by dsimp [c1]; ring
    rw [← heq]
    refine hsum_step_rev 0 c1 le_rfl hc1 fun k => ?_
    obtain ⟨g22, hg22⟩ := hget2 k
    have hκ : 0 ≤ (l₁ - μ₁)⁻¹ / 2 + μ₂ / l₁ * (l₁ - μ₁)⁻¹ -
        μ₂ * (μ₂ + l₁) / l₁ ^ 2 / (2 * μ₂) := by
      have heqκ : (l₁ - μ₁)⁻¹ / 2 + μ₂ / l₁ * (l₁ - μ₁)⁻¹ -
          μ₂ * (μ₂ + l₁) / l₁ ^ 2 / (2 * μ₂) =
          (l₁ * μ₂ + l₁ * μ₁ + μ₂ * μ₁) / (2 * l₁ ^ 2 * (l₁ - μ₁)) := by
        field_simp [hgap1.ne', hl1_pos.ne', hμ2.ne']; ring
      rw [heqκ]
      have hnum : 0 ≤ l₁ * μ₂ + l₁ * μ₁ + μ₂ * μ₁ := by positivity
      exact div_nonneg hnum (by positivity)
    have hst := combo_ineq_rev (l₁ := l₁)
      (β₁ := μ₂ / l₁) (β₂ := μ₂ * (μ₂ + l₁) / l₁ ^ 2) (α := l₁)
      hμ1_lt h2 hμ2 (by positivity) (by positivity)
      hcurv1 hcurv2 (hg2 k.succ) hg22 (hg1 k.castSucc.succ) (hg1 k.succ.succ) (hg2 k.castSucc) hκ
      (by field_simp [hgap1.ne', hl1_pos.ne', hμ2.ne']; ring)
    have hc0_eq : (μ₂ + μ₁) / 2 + μ₂ / l₁ * μ₁ +
        ((l₁ - μ₁)⁻¹ / 2 + μ₂ / l₁ * (l₁ - μ₁)⁻¹) * μ₁ ^ 2 -
        l₁ ^ 2 * ((l₁ - μ₁)⁻¹ / 2 + μ₂ / l₁ * (l₁ - μ₁)⁻¹ -
          μ₂ * (μ₂ + l₁) / l₁ ^ 2 / (2 * μ₂)) = 0 := by
      field_simp [hgap1.ne', hl1_pos.ne', hμ2.ne']; ring
    have hc1_eq : μ₂ * (μ₂ + l₁) / l₁ ^ 2 * μ₂ / 2 = c1 := by dsimp [c1, p6]; ring
    dsimp only at hst
    rw [hc0_eq, hc1_eq, show k.succ.castSucc = k.castSucc.succ by ext; simp] at hst
    exact hst

/-! ### Part 6: Theorems 2 & 3 (linear rates) and Proposition `prop:curvature_shifting_PGD` -/

private lemma thm_p4_linear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f₁ f₂ : E → ℝ) (μ₁ μ₂ l₂ : ℝ) (L₁ : WithTop ℝ)
    {N : ℕ} (x : Fin (N + 2) → E)
    (hN : 1 ≤ N) (hsum : 0 < μ₁ + μ₂) (hl2_nn : 0 ≤ l₂) (hl2_le : l₂ ≤ μ₁)
    (hthr : -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂) (hμ2_lt : μ₂ < l₂)
    (hass : assumptions f₁ f₂ μ₁ μ₂ L₁ (l₂ : WithTop ℝ)) (hd : dca f₁ f₂ μ₁ μ₂ x) :
    let F := f₁ - f₂
    let gap := F (x 0) - F (x (Fin.last (N + 1)))
    1 / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
      gap / (μ₁ + μ₂ + μ₁ * geom N (l₂ / μ₁)) := by
  intro F gap
  rcases hass with ⟨_, h1, h2, hc1, hc2, _, hdom, _, _⟩
  obtain ⟨g, hg1, hg2⟩ := dca_extract hd
  have hl2_pos : 0 < l₂ := by
    by_contra h0; push Not at h0
    have : l₂ = 0 := by linarith
    subst this; simp at hthr; linarith
  have hμ1 : 0 < μ₁ := by linarith
  have hgap2 : 0 < l₂ - μ₂ := by linarith
  set m := l₂ / μ₁
  have hm_pos : 0 < m := div_pos hl2_pos hμ1
  have hgeom_N : 0 ≤ geom N m := (geom_pos_of_pos N hm_pos hN).le
  have hden : 0 < μ₁ + μ₂ + μ₁ * geom N m := by positivity
  apply div_le_of_mul_le hden
  have hstep : ∀ k : Fin N,
      -geom k.val m * μ₁ / 2 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 +
        geom (k.val + 1) m * μ₁ / 2 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 ≤
        F (x k.castSucc.castSucc) - F (x k.castSucc.succ) := by
    intro k
    have hEk1 : 0 < geom (k.val + 1) m := geom_pos_of_pos (k.val + 1) hm_pos (by omega)
    have hmE : 1 ≤ m * geom (k.val + 1) m := by
      have h1_le := geom_le_of_le_pos (show 1 ≤ k.val + 1 by omega) hm_pos
      have hm1 : 1 ≤ m * geom 1 m := by
        rw [geom_succ, show geom 0 m = 0 by simp [geom]]
        simp only [mul_zero, zero_add, pow_one]
        have : m * (m⁻¹ + (m ^ 2)⁻¹) = 1 + m⁻¹ := by field_simp [hm_pos.ne']
        rw [this]; linarith [inv_pos.mpr hm_pos]
      nlinarith
    have hE1_eq : (l₂ + μ₂) / μ₁ * geom 1 m =
        (l₂ + μ₂) * (l₂ + μ₁) / l₂ ^ 2 := by
      rw [geom_succ, show geom 0 m = 0 by simp [geom]]
      dsimp [m]; field_simp [hμ1.ne', hl2_pos.ne']; ring
    have hE1_ge : 1 ≤ (l₂ + μ₂) / μ₁ * geom 1 m := by
      rw [hE1_eq, one_le_div (sq_pos_of_ne_zero hl2_pos.ne')]
      have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
      nlinarith
    have hκ_ge : 0 ≤ -1 + (l₂ + μ₂) / μ₁ * geom (k.val + 1) m := by
      have hmono := geom_le_of_le_pos (show 1 ≤ k.val + 1 by omega) hm_pos
      have hl2m2 : 0 ≤ (l₂ + μ₂) / μ₁ := by
        have h1' : -l₂ * μ₁ ≤ μ₂ * (l₂ + μ₁) := (div_le_iff₀ (by linarith : 0 < l₂ + μ₁)).mp hthr
        have : 0 ≤ l₂ + μ₂ := by nlinarith
        exact div_nonneg this hμ1.le
      nlinarith
    have hκ_eq : (l₂ - μ₂)⁻¹ / 2 + (-1 + m * geom (k.val + 1) m) * (l₂ - μ₂)⁻¹ -
        geom (k.val + 1) m / (2 * μ₁) =
        (-1 + (l₂ + μ₂) / μ₁ * geom (k.val + 1) m) / (2 * (l₂ - μ₂)) := by
      dsimp [m]; field_simp [hgap2.ne', hμ1.ne']; ring
    have hst := combo_ineq (l₂ := l₂)
      (β₁ := geom (k.val + 1) m) (β₂ := -1 + m * geom (k.val + 1) m) (α := l₂)
      h1 hμ2_lt hμ1 hEk1.le (by linarith)
      hc1 hc2 (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
      (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ)
      (by rw [hκ_eq]; exact div_nonneg hκ_ge (by positivity))
      (by dsimp [m]; field_simp [hgap2.ne', hμ1.ne']; ring)
    have hshift := geom_mul_sq_shift k.val hm_pos.ne'
    have hc0_eq : (μ₁ + μ₂) / 2 + (-1 + m * geom (k.val + 1) m) * μ₂ +
        ((l₂ - μ₂)⁻¹ / 2 + (-1 + m * geom (k.val + 1) m) * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
        l₂ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + (-1 + m * geom (k.val + 1) m) * (l₂ - μ₂)⁻¹ -
          geom (k.val + 1) m / (2 * μ₁)) =
        -geom k.val m * μ₁ / 2 := by
      have hsimp : (μ₁ + μ₂) / 2 + (-1 + m * geom (k.val + 1) m) * μ₂ +
          ((l₂ - μ₂)⁻¹ / 2 + (-1 + m * geom (k.val + 1) m) * (l₂ - μ₂)⁻¹) * (μ₂ ^ 2 - l₂ ^ 2) +
          l₂ ^ 2 * (geom (k.val + 1) m / (2 * μ₁)) =
          -(μ₁ / 2) * (m ^ 2 * geom (k.val + 1) m - (m + 1)) := by
        dsimp [m]; field_simp [hgap2.ne', hμ1.ne']; ring
      have hshift' : m ^ 2 * geom (k.val + 1) m - (m + 1) = geom k.val m := by linarith
      linear_combination hsimp - (μ₁ / 2) * hshift'
    dsimp only at hst
    rw [hc0_eq] at hst
    exact hst
  have htel : geom N m * μ₁ / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
      ∑ k : Fin N, (F (x k.castSucc.castSucc) - F (x k.castSucc.succ)) := by
    have hsum_eq : ∀ M : ℕ, (y : Fin (M + 2) → E) →
        (∀ k : Fin M, -geom k.val m * μ₁ / 2 * ‖y k.castSucc.castSucc - y k.castSucc.succ‖ ^ 2 +
          geom (k.val + 1) m * μ₁ / 2 * ‖y k.castSucc.succ - y k.succ.succ‖ ^ 2 ≤
          F (y k.castSucc.castSucc) - F (y k.castSucc.succ)) →
        geom M m * μ₁ / 2 * ‖y (Fin.castSucc (Fin.last M)) - y (Fin.last (M + 1))‖ ^ 2 ≤
          ∑ k : Fin M, (F (y k.castSucc.castSucc) - F (y k.castSucc.succ)) := by
      intro M; induction M with
      | zero => intro y _; simp [geom]
      | succ M ih =>
        intro y hy
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun i => y i.castSucc) (fun k => hy k.castSucc)
        have hlast := hy (Fin.last M)
        simp only [Fin.val_last] at hlast
        rw [show (Fin.last M).castSucc.succ = (Fin.last (M + 1)).castSucc by ext; simp,
            show (Fin.last M).succ.succ = Fin.last (M + 2) by ext; simp] at hlast
        have h1eq : (Fin.last (M + 1)).castSucc = (Fin.last M).castSucc.succ := by ext; simp
        have hsum_eq' : ∑ k : Fin M, (F (y k.castSucc.castSucc.castSucc) - F (y k.castSucc.succ.castSucc)) =
            ∑ i : Fin M, (F (y i.castSucc.castSucc.castSucc) - F (y i.castSucc.castSucc.succ)) :=
          Finset.sum_congr rfl fun k _ => by
            rw [show k.castSucc.succ.castSucc = k.castSucc.castSucc.succ by ext; simp]
        rw [hsum_eq', h1eq] at hprev
        rw [h1eq] at hlast
        rw [h1eq, show Fin.last (M + 1 + 1) = Fin.last (M + 2) by ext; simp]
        linarith
    exact hsum_eq N x hstep
  obtain ⟨g2last, hg2last⟩ := hdom (x (Fin.last (N + 1))) ⟨g (Fin.last (N + 1)), hg1 (Fin.last (N + 1))⟩
  have hBN : (μ₁ + μ₂) / 2 * ‖x (Fin.last N).castSucc - x (Fin.last (N + 1))‖ ^ 2 ≤
      F (x (Fin.last N).castSucc) - F (x (Fin.last (N + 1))) :=
    (base_ineqs h1 h2 hc1 hc2 (hg1 (Fin.last N).castSucc) (hg1 (Fin.last (N + 1)))
      (hg2 (Fin.last N)) hg2last).2.2.2.1
  have hgap_eq := gap_sum F x
  rw [Fin.sum_univ_castSucc, Fin.succ_last] at hgap_eq
  dsimp only [gap]
  linarith

private lemma thm_p5_linear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f₁ f₂ : E → ℝ) (μ₁ μ₂ l₂ : ℝ) (L₁ : WithTop ℝ)
    {N : ℕ} (x : Fin (N + 2) → E)
    (hN : 1 ≤ N) (hsum : 0 < μ₁ + μ₂) (hl2_sum : l₂ + μ₂ ≤ 0)
    (hass : assumptions f₁ f₂ μ₁ μ₂ L₁ (l₂ : WithTop ℝ)) (hd : dca f₁ f₂ μ₁ μ₂ x) :
    let F := f₁ - f₂
    let gap := F (x 0) - F (x (Fin.last (N + 1)))
    1 / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
      gap / (μ₁ + μ₂ + μ₁ * geom N (μ₂ / μ₁)) := by
  intro F gap
  rcases hass with ⟨_, h1, h2, hc1, hc2, _, hdom, _, _⟩
  obtain ⟨g, hg1, hg2⟩ := dca_extract hd
  have hμ2_lt : μ₂ < l₂ := WithTop.coe_lt_coe.mp h2
  have hgap2 : 0 < l₂ - μ₂ := by linarith
  have hμ2_neg : μ₂ < 0 := by linarith
  have hμ1 : 0 < μ₁ := by linarith
  set ρ := μ₂ / μ₁
  have hρ0 : ρ < 0 := div_neg_of_neg_of_pos hμ2_neg hμ1
  have hρ1 : -1 < ρ := by rw [lt_div_iff₀ hμ1]; linarith
  have hgeom_N : 0 ≤ geom N ρ := (lt_of_lt_of_le (geom_one_neg_pos hρ0 hρ1) (geom_le_of_le_neg hN hρ0 hρ1)).le
  have hden : 0 < μ₁ + μ₂ + μ₁ * geom N ρ := by positivity
  apply div_le_of_mul_le hden
  have hstep : ∀ k : Fin N,
      -geom k.val ρ * μ₁ / 2 * ‖x k.castSucc.castSucc - x k.castSucc.succ‖ ^ 2 +
        geom (k.val + 1) ρ * μ₁ / 2 * ‖x k.castSucc.succ - x k.succ.succ‖ ^ 2 ≤
        F (x k.castSucc.castSucc) - F (x k.castSucc.succ) := by
    intro k
    have hEk1 : 0 < geom (k.val + 1) ρ :=
      lt_of_lt_of_le (geom_one_neg_pos hρ0 hρ1) (geom_le_of_le_neg (by omega) hρ0 hρ1)
    have hκ_eq : (l₂ - μ₂)⁻¹ / 2 + (-ρ * geom (k.val + 1) ρ) * (l₂ - μ₂)⁻¹ -
        geom (k.val + 1) ρ / (2 * μ₁) =
        (1 - (l₂ + μ₂) / μ₁ * geom (k.val + 1) ρ) / (2 * (l₂ - μ₂)) := by
      dsimp [ρ]; field_simp [hgap2.ne', hμ1.ne']; ring
    have hκ_ge : 0 ≤ 1 - (l₂ + μ₂) / μ₁ * geom (k.val + 1) ρ := by
      have : (l₂ + μ₂) / μ₁ * geom (k.val + 1) ρ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hl2_sum hμ1.le) hEk1.le
      linarith
    have hst := combo_ineq (l₂ := l₂)
      (β₁ := geom (k.val + 1) ρ) (β₂ := -ρ * geom (k.val + 1) ρ) (α := μ₂)
      h1 hμ2_lt hμ1 hEk1.le (mul_nonneg (by linarith) hEk1.le)
      hc1 hc2 (hg1 k.castSucc.castSucc) (hg1 k.castSucc.succ)
      (hg2 k.castSucc) (hg2 k.succ) (hg1 k.succ.succ)
      (by rw [hκ_eq]; exact div_nonneg hκ_ge (by positivity))
      (by dsimp [ρ]; field_simp [hgap2.ne', hμ1.ne']; ring)
    have hshift := geom_mul_sq_shift k.val hρ0.ne
    have hc0_eq : (μ₁ + μ₂) / 2 + (-ρ * geom (k.val + 1) ρ) * μ₂ +
        ((l₂ - μ₂)⁻¹ / 2 + (-ρ * geom (k.val + 1) ρ) * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
        μ₂ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + (-ρ * geom (k.val + 1) ρ) * (l₂ - μ₂)⁻¹ -
          geom (k.val + 1) ρ / (2 * μ₁)) =
        -geom k.val ρ * μ₁ / 2 := by
      have hsimp : (μ₁ + μ₂) / 2 + (-ρ * geom (k.val + 1) ρ) * μ₂ +
          ((l₂ - μ₂)⁻¹ / 2 + (-ρ * geom (k.val + 1) ρ) * (l₂ - μ₂)⁻¹) * μ₂ ^ 2 -
          μ₂ ^ 2 * ((l₂ - μ₂)⁻¹ / 2 + (-ρ * geom (k.val + 1) ρ) * (l₂ - μ₂)⁻¹ -
            geom (k.val + 1) ρ / (2 * μ₁)) =
          μ₁ / 2 * (ρ + 1) - μ₁ / 2 * (ρ ^ 2 * geom (k.val + 1) ρ) := by
        dsimp [ρ]; field_simp [hμ1.ne']; ring
      linear_combination hsimp - (μ₁ / 2) * hshift
    dsimp only at hst
    rw [hc0_eq] at hst
    exact hst
  have htel : geom N ρ * μ₁ / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
      ∑ k : Fin N, (F (x k.castSucc.castSucc) - F (x k.castSucc.succ)) := by
    have hsum_eq : ∀ M : ℕ, (y : Fin (M + 2) → E) →
        (∀ k : Fin M, -geom k.val ρ * μ₁ / 2 * ‖y k.castSucc.castSucc - y k.castSucc.succ‖ ^ 2 +
          geom (k.val + 1) ρ * μ₁ / 2 * ‖y k.castSucc.succ - y k.succ.succ‖ ^ 2 ≤
          F (y k.castSucc.castSucc) - F (y k.castSucc.succ)) →
        geom M ρ * μ₁ / 2 * ‖y (Fin.castSucc (Fin.last M)) - y (Fin.last (M + 1))‖ ^ 2 ≤
          ∑ k : Fin M, (F (y k.castSucc.castSucc) - F (y k.castSucc.succ)) := by
      intro M; induction M with
      | zero => intro y _; simp [geom]
      | succ M ih =>
        intro y hy
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun i => y i.castSucc) (fun k => hy k.castSucc)
        have hlast := hy (Fin.last M)
        simp only [Fin.val_last] at hlast
        rw [show (Fin.last M).castSucc.succ = (Fin.last (M + 1)).castSucc by ext; simp,
            show (Fin.last M).succ.succ = Fin.last (M + 2) by ext; simp] at hlast
        have h1eq : (Fin.last (M + 1)).castSucc = (Fin.last M).castSucc.succ := by ext; simp
        have hsum_eq' : ∑ k : Fin M, (F (y k.castSucc.castSucc.castSucc) - F (y k.castSucc.succ.castSucc)) =
            ∑ i : Fin M, (F (y i.castSucc.castSucc.castSucc) - F (y i.castSucc.castSucc.succ)) :=
          Finset.sum_congr rfl fun k _ => by
            rw [show k.castSucc.succ.castSucc = k.castSucc.castSucc.succ by ext; simp]
        rw [hsum_eq', h1eq] at hprev
        rw [h1eq] at hlast
        rw [h1eq, show Fin.last (M + 1 + 1) = Fin.last (M + 2) by ext; simp]
        linarith
    exact hsum_eq N x hstep
  obtain ⟨g2last, hg2last⟩ := hdom (x (Fin.last (N + 1))) ⟨g (Fin.last (N + 1)), hg1 (Fin.last (N + 1))⟩
  have hBN : (μ₁ + μ₂) / 2 * ‖x (Fin.last N).castSucc - x (Fin.last (N + 1))‖ ^ 2 ≤
      F (x (Fin.last N).castSucc) - F (x (Fin.last (N + 1))) :=
    (base_ineqs h1 h2 hc1 hc2 (hg1 (Fin.last N).castSucc) (hg1 (Fin.last (N + 1)))
      (hg2 (Fin.last N)) hg2last).2.2.2.1
  have hgap_eq := gap_sum F x
  rw [Fin.sum_univ_castSucc, Fin.succ_last] at hgap_eq
  dsimp only [gap]
  linarith

private lemma pgd_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ h : E → ℝ) (μφ μh γ lam : ℝ) (x xNext : E)
    (_ : 0 < γ) (_ : lam < γ⁻¹) :
    let φ' : E → ℝ := fun z => φ z - lam / 2 * ‖z‖ ^ 2
    let h' : E → ℝ := fun z => h z + lam / 2 * ‖z‖ ^ 2
    let γ' : ℝ := (γ⁻¹ - lam)⁻¹
    pgdStep φ h μφ μh γ x xNext ↔ pgdStep φ' h' (μφ - lam) (μh + lam) γ' x xNext := by
  intro φ' h' γ'
  have hsub_add : ∀ (f : E → ℝ) (μ c : ℝ) (p g : E),
      subgradient f μ p g ↔ subgradient (fun z => f z + c / 2 * ‖z‖ ^ 2) (μ + c) p (g + c • p) := by
    intro f μ c p g
    constructor <;> intro hf y <;> have hy := hf y <;> dsimp only at hy ⊢
    · have hn : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫ + ‖y - p‖ ^ 2 := by
        have := norm_add_sq_real p (y - p); rwa [add_sub_cancel] at this
      have hi : ⟪g + c • p, y - p⟫ = ⟪g, y - p⟫ + c * ⟪p, y - p⟫ := by
        rw [inner_add_left, real_inner_smul_left]
      rw [hn, hi]; linarith
    · have hn : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫ + ‖y - p‖ ^ 2 := by
        have := norm_add_sq_real p (y - p); rwa [add_sub_cancel] at this
      have hi : ⟪g + c • p, y - p⟫ = ⟪g, y - p⟫ + c * ⟪p, y - p⟫ := by
        rw [inner_add_left, real_inner_smul_left]
      rw [hn, hi] at hy; linarith
  have hγ'_inv : γ'⁻¹ = γ⁻¹ - lam := inv_inv _
  have hφ_eq : (fun z => φ z + -lam / 2 * ‖z‖ ^ 2) = φ' := by
    funext z; dsimp [φ']; ring
  have hφ_back : (fun z => φ' z + lam / 2 * ‖z‖ ^ 2) = φ := by
    funext z; dsimp [φ']; ring
  have hh_back : (fun z => h' z + -lam / 2 * ‖z‖ ^ 2) = h := by
    funext z; dsimp [h']; ring
  constructor
  · rintro ⟨gφ, gh, h1, h2, hopt⟩
    refine ⟨gφ + (-lam) • x, gh + lam • xNext, ?_, ?_, ?_⟩
    · have := (hsub_add φ μφ (-lam) x gφ).mp h1
      rw [hφ_eq, show μφ + -lam = μφ - lam by ring] at this
      exact this
    · exact (hsub_add h μh lam xNext gh).mp h2
    · rw [hγ'_inv]
      calc (gφ + (-lam) • x) + (gh + lam • xNext) + (γ⁻¹ - lam) • (xNext - x)
          = gφ + gh + γ⁻¹ • (xNext - x) := by module
        _ = 0 := hopt
  · rintro ⟨gφ', gh', h1, h2, hopt⟩
    refine ⟨gφ' + lam • x, gh' + (-lam) • xNext, ?_, ?_, ?_⟩
    · have := (hsub_add φ' (μφ - lam) lam x gφ').mp h1
      rw [hφ_back, show μφ - lam + lam = μφ by ring] at this
      exact this
    · have := (hsub_add h' (μh + lam) (-lam) xNext gh').mp h2
      rw [hh_back, show μh + lam + -lam = μh by ring] at this
      exact this
    · rw [hγ'_inv] at hopt
      calc (gφ' + lam • x) + (gh' + (-lam) • xNext) + γ⁻¹ • (xNext - x)
          = gφ' + gh' + (γ⁻¹ - lam) • (xNext - x) := by module
        _ = 0 := hopt

end OMA.P_arxiv_2506_01791_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_01791_c2.main :=
  ⟨OMA.P_arxiv_2506_01791_c2.rate_sep,
   fun {_} [_] [_] [_] _ _ _ _ _ _ _ _ _ _ _ => OMA.P_arxiv_2506_01791_c2.base_ineqs,
   fun {_} [_] [_] [_] => OMA.P_arxiv_2506_01791_c2.thm_dca_rates,
   fun {_} [_] [_] [_] => OMA.P_arxiv_2506_01791_c2.thm_p4_linear,
   fun {_} [_] [_] [_] => OMA.P_arxiv_2506_01791_c2.thm_p5_linear,
   fun {_} [_] [_] => OMA.P_arxiv_2506_01791_c2.pgd_shift⟩