import OMAStatements.S_arxiv_2506_05036_c2

namespace OMA_P_2506_05036_c2

open Filter
open scoped Topology BigOperators
open OMA.S_arxiv_2506_05036_c2

/-! ### Part 1: Parent equal-radius hyperbolic angle and exact sine-squared identity -/

private lemma part1 (Θ : ℝ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    ContDiffOn ℝ 1 (equalRadiusAngle Θ) (Set.Ioi 0) ∧
    StrictAntiOn (equalRadiusAngle Θ) (Set.Ioi 0) ∧
    Tendsto (equalRadiusAngle Θ) (𝓝[>] 0) (𝓝 (Θ / 2)) ∧
    Tendsto (equalRadiusAngle Θ) atTop (𝓝 0) ∧
    ∀ t : ℝ, (Real.sin (equalRadiusAngle Θ t)) ^ 2 =
      (Real.sin Θ) ^ 2 / (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2) := by
  have hcos_half_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_half_pos : 0 < Real.sin (Θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htan_pos : 0 < Real.tan (Θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcosh_pos : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  have hcont : ContDiffOn ℝ 1 (equalRadiusAngle Θ) (Set.Ioi 0) := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ => Real.tan (Θ / 2) / Real.cosh t) :=
      contDiff_const.div Real.contDiff_cosh (fun t => (hcosh_pos t).ne')
    exact (Real.contDiff_arctan.comp h1).contDiffOn
  have hderiv : ∀ t : ℝ, HasDerivAt (equalRadiusAngle Θ)
      (-(Real.tan (Θ / 2) * Real.sinh t) / ((Real.cosh t) ^ 2 + (Real.tan (Θ / 2)) ^ 2)) t := by
    intro t
    have hq : HasDerivAt (fun x : ℝ => Real.tan (Θ / 2) / Real.cosh x)
        (-(Real.tan (Θ / 2) * Real.sinh t) / (Real.cosh t) ^ 2) t :=
      ((hasDerivAt_const t (Real.tan (Θ / 2))).div (Real.hasDerivAt_cosh t)
        (hcosh_pos t).ne').congr_deriv (by ring)
    refine (hq.arctan).congr_deriv ?_
    have hc := (hcosh_pos t).ne'
    have hd : (Real.cosh t) ^ 2 + (Real.tan (Θ / 2)) ^ 2 ≠ 0 := by positivity
    field_simp [hc, hd]
  have hanti : StrictAntiOn (equalRadiusAngle Θ) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont.continuousOn (fun t ht => ?_)
    have ht_pos : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hderiv t).deriv]
    apply div_neg_of_neg_of_pos
    · exact neg_neg_of_pos (mul_pos htan_pos (Real.sinh_pos_iff.mpr ht_pos))
    · positivity
  have h0 : Tendsto (equalRadiusAngle Θ) (𝓝[>] 0) (𝓝 (Θ / 2)) := by
    have hval : equalRadiusAngle Θ 0 = Θ / 2 := by
      simp [equalRadiusAngle, Real.arctan_tan (show -(Real.pi / 2) < Θ / 2 by linarith)
        (show Θ / 2 < Real.pi / 2 by linarith)]
    rw [← hval]
    exact (hderiv 0).continuousAt.continuousWithinAt
  have hinf : Tendsto (equalRadiusAngle Θ) atTop (𝓝 0) := by
    have hcosh_inf : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun t => ?_)
        (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hdiv : Tendsto (fun t : ℝ => Real.tan (Θ / 2) / Real.cosh t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcosh_inf
    have hcomp := (Real.continuous_arctan.continuousAt (x := 0)).tendsto.comp hdiv
    rw [Real.arctan_zero] at hcomp
    exact hcomp
  have hsin_sq : ∀ t : ℝ, (Real.sin (equalRadiusAngle Θ t)) ^ 2 =
      (Real.sin Θ) ^ 2 / (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2) := by
    intro t
    dsimp only [equalRadiusAngle]
    rw [Real.sin_arctan]
    have hden_pos : 0 < 1 + (Real.tan (Θ / 2) / Real.cosh t) ^ 2 := by positivity
    rw [div_pow, Real.sq_sqrt hden_pos.le]
    have h1c_pos : 0 < 1 + Real.cos Θ := by
      have : Real.cos Θ = 2 * (Real.cos (Θ / 2)) ^ 2 - 1 := by
        simpa [show 2 * (Θ / 2) = Θ by ring] using Real.cos_two_mul (Θ / 2)
      nlinarith [sq_pos_of_pos hcos_half_pos]
    have hsin_id : (Real.sin Θ) ^ 2 = (1 - Real.cos Θ) * (1 + Real.cos Θ) := by
      nlinarith [Real.sin_sq_add_cos_sq Θ]
    have htan_sq : (Real.tan (Θ / 2)) ^ 2 = (1 - Real.cos Θ) / (1 + Real.cos Θ) := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have h1 : Real.cos Θ = 2 * (Real.cos (Θ / 2)) ^ 2 - 1 := by
        simpa [show 2 * (Θ / 2) = Θ by ring] using Real.cos_two_mul (Θ / 2)
      have h2 : (Real.sin (Θ / 2)) ^ 2 = (1 - Real.cos Θ) / 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (Θ / 2)]
      have h3 : (Real.cos (Θ / 2)) ^ 2 = (1 + Real.cos Θ) / 2 := by linarith
      rw [h2, h3]; field_simp [h1c_pos.ne']
    have hcosh_sq : (Real.cosh t) ^ 2 = 1 + (Real.sinh t) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hcd : (Real.cosh t) ^ 2 + (Real.tan (Θ / 2)) ^ 2 =
        (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2) / (1 + Real.cos Θ) ^ 2 := by
      rw [hcosh_sq, htan_sq]; field_simp [h1c_pos.ne']; ring
    have hmain_pos : 0 < 2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2 := by positivity
    rw [div_pow, show (Real.tan (Θ / 2)) ^ 2 / (Real.cosh t) ^ 2 /
        (1 + (Real.tan (Θ / 2)) ^ 2 / (Real.cosh t) ^ 2) =
        (Real.tan (Θ / 2)) ^ 2 / ((Real.cosh t) ^ 2 + (Real.tan (Θ / 2)) ^ 2) by
      field_simp [(hcosh_pos t).ne'], hcd, htan_sq, hsin_id]
    field_simp [h1c_pos.ne', hmain_pos.ne']
  exact ⟨hcont, hanti, h0, hinf, hsin_sq⟩

/-! ### Part 2: Euclidean two-circle angle theory -/

private lemma eucLen_sq_id1 (Θ ri rj : ℝ) :
    (eucLen Θ ri rj) ^ 2 = (ri + rj * Real.cos Θ) ^ 2 + (rj * Real.sin Θ) ^ 2 := by
  have hnn : 0 ≤ ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
    nlinarith [Real.sin_sq_add_cos_sq Θ, sq_nonneg (ri + rj * Real.cos Θ), sq_nonneg (rj * Real.sin Θ)]
  rw [eucLen, Real.sq_sqrt hnn]
  nlinarith [Real.sin_sq_add_cos_sq Θ]

private lemma eucLen_sq_id2 (Θ ri rj : ℝ) :
    (eucLen Θ ri rj) ^ 2 = (rj + ri * Real.cos Θ) ^ 2 + (ri * Real.sin Θ) ^ 2 := by
  have hnn : 0 ≤ ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
    nlinarith [Real.sin_sq_add_cos_sq Θ, sq_nonneg (ri + rj * Real.cos Θ), sq_nonneg (rj * Real.sin Θ)]
  rw [eucLen, Real.sq_sqrt hnn]
  nlinarith [Real.sin_sq_add_cos_sq Θ]

private lemma eucLen_pos {Θ ri rj : ℝ} (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) (hrj : 0 < rj) :
    0 < eucLen Θ ri rj := by
  have hs : 0 < rj * Real.sin Θ := mul_pos hrj (Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ)
  have hsq : 0 < (eucLen Θ ri rj) ^ 2 := by rw [eucLen_sq_id1]; positivity
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)

private lemma euc_cos_bounds {Θ ri rj : ℝ} (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) (hrj : 0 < rj) :
    -1 < (ri + rj * Real.cos Θ) / eucLen Θ ri rj ∧
    (ri + rj * Real.cos Θ) / eucLen Θ ri rj < 1 := by
  have hl : 0 < eucLen Θ ri rj := eucLen_pos (ri := ri) hΘ0 hΘπ hrj
  have hs : 0 < (rj * Real.sin Θ) ^ 2 :=
    sq_pos_of_pos (mul_pos hrj (Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ))
  have hsq : (ri + rj * Real.cos Θ) ^ 2 < (eucLen Θ ri rj) ^ 2 := by
    rw [eucLen_sq_id1]; linarith
  have habs : |ri + rj * Real.cos Θ| < eucLen Θ ri rj := by
    have := sq_lt_sq.mp hsq; rwa [abs_of_pos hl] at this
  constructor
  · rw [lt_div_iff₀ hl]; linarith [(abs_lt.mp habs).1]
  · rw [div_lt_iff₀ hl]; linarith [(abs_lt.mp habs).2]

private lemma part2 (Θ : ℝ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    (∀ t : ℝ, 0 < t → eucAngle Θ t t = Θ / 2) ∧
    (∀ ri rj : ℝ, 0 < ri → 0 < rj →
      0 < eucAngle Θ ri rj ∧ eucAngle Θ ri rj < Real.pi ∧
      Real.sin (eucAngle Θ ri rj) = rj * Real.sin Θ / eucLen Θ ri rj) ∧
    (∀ ui uj : ℝ,
      let ri := Real.exp ui
      let rj := Real.exp uj
      let d := ri * rj * Real.sin Θ / eucLen Θ ri rj
      let l := eucLen Θ ri rj
      HasDerivAt (fun x => eucAngle Θ (Real.exp x) rj) (-(d / l)) ui ∧
      HasDerivAt (fun y => eucAngle Θ ri (Real.exp y)) (d / l) uj ∧
      0 < d / l ∧ d / l ≤ eucAngle Θ ri rj / Real.sin Θ ∧
      -(eucAngle Θ ri rj / Real.sin Θ) ≤ -(d / l) ∧ -(d / l) < 0) ∧
    (∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
      ∀ ui uj ui' uj' : ℝ, |ui' - ui| ≤ ε → |uj' - uj| ≤ ε →
        eucAngle Θ (Real.exp ui') (Real.exp uj') ≤
          C * eucAngle Θ (Real.exp ui) (Real.exp uj)) ∧
    (∀ ri rj : ℝ, 0 < ri → 0 < rj →
      (ri ≤ rj → eucAngle Θ ri ri ≤ eucAngle Θ ri rj ∧ eucAngle Θ rj rj ≤ eucAngle Θ ri rj) ∧
      (rj ≤ ri → eucAngle Θ ri rj ≤ eucAngle Θ ri ri ∧ eucAngle Θ ri rj ≤ eucAngle Θ rj rj)) := by
  have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ
  have heq : ∀ t : ℝ, 0 < t → eucAngle Θ t t = Θ / 2 := by
    intro t ht
    have hcos_h : 0 < Real.cos (Θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h1c : 1 + Real.cos Θ = 2 * (Real.cos (Θ / 2)) ^ 2 := by
      have := Real.cos_two_mul (Θ / 2); rw [show 2 * (Θ / 2) = Θ by ring] at this; linarith
    have hl : eucLen Θ t t = 2 * t * Real.cos (Θ / 2) := by
      dsimp only [eucLen]
      rw [show t ^ 2 + t ^ 2 + 2 * t * t * Real.cos Θ = (2 * t * Real.cos (Θ / 2)) ^ 2 by
        nlinarith [h1c]]
      exact Real.sqrt_sq (by positivity)
    dsimp only [eucAngle]
    rw [hl, show (t + t * Real.cos Θ) / (2 * t * Real.cos (Θ / 2)) = Real.cos (Θ / 2) by
      rw [show t + t * Real.cos Θ = t * (1 + Real.cos Θ) by ring, h1c]
      field_simp [ht.ne', hcos_h.ne']]
    exact Real.arccos_cos (by linarith) (by linarith)
  have hrng : ∀ ri rj : ℝ, 0 < ri → 0 < rj →
      0 < eucAngle Θ ri rj ∧ eucAngle Θ ri rj < Real.pi ∧
      Real.sin (eucAngle Θ ri rj) = rj * Real.sin Θ / eucLen Θ ri rj := by
    intro ri rj _ hrj
    have ⟨hlo, hhi⟩ := euc_cos_bounds (ri := ri) hΘ0 hΘπ hrj
    have hl := eucLen_pos (ri := ri) hΘ0 hΘπ hrj
    refine ⟨Real.arccos_pos.mpr hhi, Real.arccos_lt_pi.mpr hlo, ?_⟩
    dsimp only [eucAngle]
    rw [Real.sin_arccos]
    have h1 : 1 - ((ri + rj * Real.cos Θ) / eucLen Θ ri rj) ^ 2 =
        (rj * Real.sin Θ / eucLen Θ ri rj) ^ 2 := by
      have hsq := eucLen_sq_id1 Θ ri rj
      field_simp [hl.ne']; linarith
    rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hrj.le hsinΘ.le) hl.le)]
  have hvar : ∀ ui uj : ℝ,
      let ri := Real.exp ui
      let rj := Real.exp uj
      let d := ri * rj * Real.sin Θ / eucLen Θ ri rj
      let l := eucLen Θ ri rj
      HasDerivAt (fun x => eucAngle Θ (Real.exp x) rj) (-(d / l)) ui ∧
      HasDerivAt (fun y => eucAngle Θ ri (Real.exp y)) (d / l) uj ∧
      0 < d / l ∧ d / l ≤ eucAngle Θ ri rj / Real.sin Θ ∧
      -(eucAngle Θ ri rj / Real.sin Θ) ≤ -(d / l) ∧ -(d / l) < 0 := by
    intro ui uj ri rj d l
    have hri : 0 < ri := Real.exp_pos ui
    have hrj : 0 < rj := Real.exp_pos uj
    have hl : 0 < l := eucLen_pos hΘ0 hΘπ hrj
    have hlsq : l ^ 2 = ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
      dsimp only [l, eucLen]
      have hnn : 0 ≤ ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
        nlinarith [eucLen_sq_id1 Θ ri rj, sq_nonneg (ri + rj * Real.cos Θ),
          sq_nonneg (rj * Real.sin Θ), Real.sin_sq_add_cos_sq Θ]
      exact Real.sq_sqrt hnn
    have hsub_id : l ^ 2 - (ri + rj * Real.cos Θ) ^ 2 = (rj * Real.sin Θ) ^ 2 := by
      rw [eucLen_sq_id1]; ring
    have hsqrt_id : Real.sqrt (1 - ((ri + rj * Real.cos Θ) / l) ^ 2) = rj * Real.sin Θ / l := by
      rw [show 1 - ((ri + rj * Real.cos Θ) / l) ^ 2 = (rj * Real.sin Θ / l) ^ 2 by
        field_simp [hl.ne']; linarith [hsub_id],
        Real.sqrt_sq (div_nonneg (mul_nonneg hrj.le hsinΘ.le) hl.le)]
    have hdi : HasDerivAt (fun x => eucAngle Θ (Real.exp x) rj) (-(d / l)) ui := by
      have hr : HasDerivAt (fun x : ℝ => Real.exp x) ri ui := Real.hasDerivAt_exp ui
      have hnum : HasDerivAt (fun x => Real.exp x + rj * Real.cos Θ) ri ui := hr.add_const _
      have harg : HasDerivAt (fun x => (Real.exp x) ^ 2 + rj ^ 2 + 2 * Real.exp x * rj * Real.cos Θ)
          (2 * ri * (ri + rj * Real.cos Θ)) ui := by
        have h := ((hr.pow 2).add_const (rj ^ 2)).add (((hr.const_mul 2).mul_const rj).mul_const (Real.cos Θ))
        exact h.congr_deriv (by dsimp [ri]; ring)
      have hlen : HasDerivAt (fun x => eucLen Θ (Real.exp x) rj)
          (ri * (ri + rj * Real.cos Θ) / l) ui := by
        have hpos_val : 0 < ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
          rw [← hlsq]; positivity
        refine (harg.sqrt hpos_val.ne').congr_deriv ?_
        have hl_eq : Real.sqrt (Real.exp ui ^ 2 + rj ^ 2 + 2 * Real.exp ui * rj * Real.cos Θ) = l := by
          dsimp only [l, eucLen, ri]
        rw [hl_eq]; field_simp [hl.ne']
      have hc : HasDerivAt (fun x => (Real.exp x + rj * Real.cos Θ) / eucLen Θ (Real.exp x) rj)
          ((ri * l - (ri + rj * Real.cos Θ) * (ri * (ri + rj * Real.cos Θ) / l)) / l ^ 2) ui :=
        hnum.div hlen hl.ne'
      have ⟨hlo, hhi⟩ := euc_cos_bounds (ri := ri) hΘ0 hΘπ hrj
      refine ((Real.hasDerivAt_arccos (ne_of_gt hlo) (ne_of_lt hhi)).comp ui hc).congr_deriv ?_
      change -(1 / Real.sqrt (1 - ((ri + rj * Real.cos Θ) / l) ^ 2)) *
          ((ri * l - (ri + rj * Real.cos Θ) * (ri * (ri + rj * Real.cos Θ) / l)) / l ^ 2) = -(d / l)
      rw [hsqrt_id]
      have hquot : (ri * l - (ri + rj * Real.cos Θ) * (ri * (ri + rj * Real.cos Θ) / l)) / l ^ 2 =
          ri * (rj * Real.sin Θ) ^ 2 / l ^ 3 := by
        rw [show (ri * l - (ri + rj * Real.cos Θ) * (ri * (ri + rj * Real.cos Θ) / l)) / l ^ 2 =
            ri * (l ^ 2 - (ri + rj * Real.cos Θ) ^ 2) / l ^ 3 by field_simp [hl.ne'],
          hsub_id]
      rw [hquot]; dsimp only [d, l]; field_simp [hl.ne', hsinΘ.ne', hrj.ne']
    have hdj : HasDerivAt (fun y => eucAngle Θ ri (Real.exp y)) (d / l) uj := by
      have hr : HasDerivAt (fun y : ℝ => Real.exp y) rj uj := Real.hasDerivAt_exp uj
      have hnum : HasDerivAt (fun y => ri + Real.exp y * Real.cos Θ) (rj * Real.cos Θ) uj := by
        simpa using (hr.mul_const (Real.cos Θ)).const_add ri
      have harg : HasDerivAt (fun y => ri ^ 2 + (Real.exp y) ^ 2 + 2 * ri * Real.exp y * Real.cos Θ)
          (2 * rj * (rj + ri * Real.cos Θ)) uj := by
        have h := ((hr.pow 2).const_add (ri ^ 2)).add (((hr.const_mul (2 * ri))).mul_const (Real.cos Θ))
        exact h.congr_deriv (by dsimp [rj]; ring)
      have hlen : HasDerivAt (fun y => eucLen Θ ri (Real.exp y))
          (rj * (rj + ri * Real.cos Θ) / l) uj := by
        have hpos_val : 0 < ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ := by
          rw [← hlsq]; positivity
        refine (harg.sqrt hpos_val.ne').congr_deriv ?_
        have hl_eq : Real.sqrt (ri ^ 2 + Real.exp uj ^ 2 + 2 * ri * Real.exp uj * Real.cos Θ) = l := by
          dsimp only [l, eucLen, rj]
        rw [hl_eq]; field_simp [hl.ne']
      have hc : HasDerivAt (fun y => (ri + Real.exp y * Real.cos Θ) / eucLen Θ ri (Real.exp y))
          ((rj * Real.cos Θ * l - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ) / l)) / l ^ 2) uj :=
        hnum.div hlen hl.ne'
      have ⟨hlo, hhi⟩ := euc_cos_bounds (ri := ri) hΘ0 hΘπ hrj
      refine ((Real.hasDerivAt_arccos (ne_of_gt hlo) (ne_of_lt hhi)).comp uj hc).congr_deriv ?_
      change -(1 / Real.sqrt (1 - ((ri + rj * Real.cos Θ) / l) ^ 2)) *
          ((rj * Real.cos Θ * l - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ) / l)) / l ^ 2) = d / l
      rw [hsqrt_id]
      have hnum_j : rj * Real.cos Θ * l ^ 2 - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ)) =
          -(ri * (rj * Real.sin Θ) ^ 2) := by
        rw [hlsq]; linear_combination ri * rj ^ 2 * Real.sin_sq_add_cos_sq Θ
      have hquot : (rj * Real.cos Θ * l - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ) / l)) / l ^ 2 =
          -(ri * (rj * Real.sin Θ) ^ 2) / l ^ 3 := by
        rw [show (rj * Real.cos Θ * l - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ) / l)) / l ^ 2 =
            (rj * Real.cos Θ * l ^ 2 - (ri + rj * Real.cos Θ) * (rj * (rj + ri * Real.cos Θ))) / l ^ 3 by
              field_simp [hl.ne'],
          hnum_j]
      rw [hquot]; dsimp only [d, l]; field_simp [hl.ne', hsinΘ.ne', hrj.ne']
    have hdl_pos : 0 < d / l := by dsimp only [d]; positivity
    have hdl_le : d / l ≤ eucAngle Θ ri rj / Real.sin Θ := by
      have hsin_eq := (hrng ri rj hri hrj).2.2
      have hri_sin_le : ri * Real.sin Θ ≤ l := by
        have hsq : (ri * Real.sin Θ) ^ 2 ≤ l ^ 2 := by rw [eucLen_sq_id2]; nlinarith [sq_nonneg (rj + ri * Real.cos Θ)]
        nlinarith [mul_pos hri hsinΘ, hl]
      have hsin_le : Real.sin (eucAngle Θ ri rj) ≤ eucAngle Θ ri rj :=
        Real.sin_le (hrng ri rj hri hrj).1.le
      have h1 : d / l = (ri / l) * Real.sin (eucAngle Θ ri rj) := by
        dsimp only [d]; rw [hsin_eq]; ring
      rw [h1]
      calc (ri / l) * Real.sin (eucAngle Θ ri rj)
          ≤ (ri / l) * eucAngle Θ ri rj := mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ ≤ (1 / Real.sin Θ) * eucAngle Θ ri rj := by
            refine mul_le_mul_of_nonneg_right ?_ (hrng ri rj hri hrj).1.le
            rw [div_le_div_iff₀ hl hsinΘ]; linarith
        _ = eucAngle Θ ri rj / Real.sin Θ := by ring
    exact ⟨hdi, hdj, hdl_pos, hdl_le, by linarith, by linarith⟩
  have hstab : ∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
      ∀ ui uj ui' uj' : ℝ, |ui' - ui| ≤ ε → |uj' - uj| ≤ ε →
        eucAngle Θ (Real.exp ui') (Real.exp uj') ≤
          C * eucAngle Θ (Real.exp ui) (Real.exp uj) := by
    intro C hC
    let C₀ : ℝ := 1 / Real.sin Θ
    have hC0_pos : 0 < C₀ := div_pos one_pos hsinΘ
    let ε : ℝ := Real.log C / (2 * C₀)
    have hε_pos : 0 < ε := div_pos (Real.log_pos hC) (by positivity)
    refine ⟨ε, hε_pos, fun ui uj ui' uj' hi hj => ?_⟩
    have hlog_step_i : |Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj)) -
        Real.log (eucAngle Θ (Real.exp ui) (Real.exp uj))| ≤ C₀ * |ui' - ui| := by
      let f : ℝ → ℝ := fun x => Real.log (eucAngle Θ (Real.exp x) (Real.exp uj))
      have hf_d : ∀ x : ℝ, HasDerivAt f
          (-(Real.exp x * Real.exp uj * Real.sin Θ / eucLen Θ (Real.exp x) (Real.exp uj) /
              eucLen Θ (Real.exp x) (Real.exp uj)) / eucAngle Θ (Real.exp x) (Real.exp uj)) x :=
        fun x => (hvar x uj).1.log (hrng _ _ (Real.exp_pos x) (Real.exp_pos uj)).1.ne'
      have hf_bd : ∀ x : ℝ, ‖deriv f x‖ ≤ C₀ := fun x => by
        rw [(hf_d x).deriv, Real.norm_eq_abs]
        have hpos := (hrng (Real.exp x) (Real.exp uj) (Real.exp_pos x) (Real.exp_pos uj)).1
        have h5 := (hvar x uj).2.2.2.2.1
        have h6 := (hvar x uj).2.2.2.2.2
        rw [abs_of_neg (div_neg_of_neg_of_pos h6 hpos)]
        rw [show -(-(Real.exp x * Real.exp uj * Real.sin Θ / eucLen Θ (Real.exp x) (Real.exp uj) /
            eucLen Θ (Real.exp x) (Real.exp uj)) / eucAngle Θ (Real.exp x) (Real.exp uj)) =
            (Real.exp x * Real.exp uj * Real.sin Θ / eucLen Θ (Real.exp x) (Real.exp uj) /
            eucLen Θ (Real.exp x) (Real.exp uj)) / eucAngle Θ (Real.exp x) (Real.exp uj) by ring]
        rw [div_le_iff₀ hpos]
        have h5' := (hvar x uj).2.2.2.1
        dsimp only [C₀]; rw [show 1 / Real.sin Θ * eucAngle Θ (Real.exp x) (Real.exp uj) =
          eucAngle Θ (Real.exp x) (Real.exp uj) / Real.sin Θ by ring]
        exact h5'
      simpa [f, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Set.univ)
          (fun x _ => (hf_d x).hasDerivWithinAt)
          (fun x _ => by rw [← (hf_d x).deriv]; exact hf_bd x)
          convex_univ (Set.mem_univ ui) (Set.mem_univ ui')
    have hlog_step_j : |Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) -
        Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj))| ≤ C₀ * |uj' - uj| := by
      let f : ℝ → ℝ := fun y => Real.log (eucAngle Θ (Real.exp ui') (Real.exp y))
      have hf_d : ∀ y : ℝ, HasDerivAt f
          ((Real.exp ui' * Real.exp y * Real.sin Θ / eucLen Θ (Real.exp ui') (Real.exp y) /
              eucLen Θ (Real.exp ui') (Real.exp y)) / eucAngle Θ (Real.exp ui') (Real.exp y)) y :=
        fun y => (hvar ui' y).2.1.log (hrng _ _ (Real.exp_pos ui') (Real.exp_pos y)).1.ne'
      have hf_bd : ∀ y : ℝ, ‖deriv f y‖ ≤ C₀ := fun y => by
        rw [(hf_d y).deriv, Real.norm_eq_abs]
        have hpos := (hrng (Real.exp ui') (Real.exp y) (Real.exp_pos ui') (Real.exp_pos y)).1
        have h3 := (hvar ui' y).2.2.1
        have h4 := (hvar ui' y).2.2.2.1
        rw [abs_of_pos (div_pos h3 hpos), div_le_iff₀ hpos]
        dsimp only [C₀]; rw [show 1 / Real.sin Θ * eucAngle Θ (Real.exp ui') (Real.exp y) =
          eucAngle Θ (Real.exp ui') (Real.exp y) / Real.sin Θ by ring]
        exact h4
      simpa [f, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Set.univ)
          (fun y _ => (hf_d y).hasDerivWithinAt)
          (fun y _ => by rw [← (hf_d y).deriv]; exact hf_bd y)
          convex_univ (Set.mem_univ uj) (Set.mem_univ uj')
    have htot : Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) -
        Real.log (eucAngle Θ (Real.exp ui) (Real.exp uj)) ≤ Real.log C := by
      have h1 : |Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) -
          Real.log (eucAngle Θ (Real.exp ui) (Real.exp uj))| ≤ 2 * C₀ * ε :=
        calc _ ≤ |Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) -
                  Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj))| +
                |Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj)) -
                  Real.log (eucAngle Θ (Real.exp ui) (Real.exp uj))| := by
                have := abs_add_le
                  (Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) -
                    Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj)))
                  (Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj)) -
                    Real.log (eucAngle Θ (Real.exp ui) (Real.exp uj)))
                simpa using this
          _ ≤ C₀ * |uj' - uj| + C₀ * |ui' - ui| := add_le_add hlog_step_j hlog_step_i
          _ ≤ C₀ * ε + C₀ * ε := by nlinarith [hC0_pos]
          _ = 2 * C₀ * ε := by ring
      have h2 : 2 * C₀ * ε = Real.log C := by dsimp only [ε]; field_simp [hC0_pos.ne']
      linarith [(abs_le.mp h1).2]
    have hp1 := (hrng (Real.exp ui) (Real.exp uj) (Real.exp_pos ui) (Real.exp_pos uj)).1
    have hp2 := (hrng (Real.exp ui') (Real.exp uj') (Real.exp_pos ui') (Real.exp_pos uj')).1
    have hlog_le : Real.log (eucAngle Θ (Real.exp ui') (Real.exp uj')) ≤
        Real.log (C * eucAngle Θ (Real.exp ui) (Real.exp uj)) := by
      rw [Real.log_mul (by linarith) hp1.ne']; linarith
    exact (Real.log_le_log_iff hp2 (mul_pos (by linarith) hp1)).mp hlog_le
  have hcomp : ∀ ri rj : ℝ, 0 < ri → 0 < rj →
      (ri ≤ rj → eucAngle Θ ri ri ≤ eucAngle Θ ri rj ∧ eucAngle Θ rj rj ≤ eucAngle Θ ri rj) ∧
      (rj ≤ ri → eucAngle Θ ri rj ≤ eucAngle Θ ri ri ∧ eucAngle Θ ri rj ≤ eucAngle Θ rj rj) := by
    intro ri rj hri hrj
    have hmono_j : Monotone (fun y : ℝ => eucAngle Θ ri (Real.exp y)) :=
      monotone_of_deriv_nonneg
        (fun y => by simpa [Real.exp_log hri] using (hvar (Real.log ri) y).2.1.differentiableAt)
        (fun y => by
          have := (hvar (Real.log ri) y).2.1
          rw [Real.exp_log hri] at this; rw [this.deriv]
          simpa [Real.exp_log hri] using (hvar (Real.log ri) y).2.2.1.le)
    have hanti_i : Antitone (fun x : ℝ => eucAngle Θ (Real.exp x) rj) :=
      antitone_of_deriv_nonpos
        (fun x => by simpa [Real.exp_log hrj] using (hvar x (Real.log rj)).1.differentiableAt)
        (fun x => by
          have := (hvar x (Real.log rj)).1
          rw [Real.exp_log hrj] at this; rw [this.deriv]
          simpa [Real.exp_log hrj] using (hvar x (Real.log rj)).2.2.2.2.2.le)
    constructor
    · intro hle
      have hlog : Real.log ri ≤ Real.log rj := Real.log_le_log hri hle
      refine ⟨by simpa [Real.exp_log hri, Real.exp_log hrj] using hmono_j hlog,
              by simpa [Real.exp_log hri, Real.exp_log hrj] using hanti_i hlog⟩
    · intro hle
      have hlog : Real.log rj ≤ Real.log ri := Real.log_le_log hrj hle
      refine ⟨by simpa [Real.exp_log hri, Real.exp_log hrj] using hmono_j hlog,
              by simpa [Real.exp_log hri, Real.exp_log hrj] using hanti_i hlog⟩
  exact ⟨heq, hrng, hvar, hstab, hcomp⟩

/-! ### Part 3: Hyperbolic two-circle angle theory -/

private lemma hypRadOfU_pos {u : ℝ} (hu : u < 0) : 0 < hypRadOfU u := by
  dsimp only [hypRadOfU]
  have he : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hpos : 0 < Real.exp u := Real.exp_pos u
  exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

private lemma hypRadOfU_deriv {u : ℝ} (hu : u < 0) :
    HasDerivAt hypRadOfU (Real.sinh (hypRadOfU u)) u := by
  have he : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have h1m : 0 < 1 - Real.exp u := by linarith
  have h1p : 0 < 1 + Real.exp u := by linarith
  have hq : HasDerivAt (fun x : ℝ => (1 + Real.exp x) / (1 - Real.exp x))
      (2 * Real.exp u / (1 - Real.exp u) ^ 2) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 1 - Real.exp x) (-Real.exp u) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_exp u)).congr_deriv (by ring)
    exact (ha.div hb h1m.ne').congr_deriv (by ring)
  refine (hq.log (div_pos h1p h1m).ne').congr_deriv ?_
  rw [Real.sinh_eq, hypRadOfU, Real.exp_log (div_pos h1p h1m), Real.exp_neg,
    Real.exp_log (div_pos h1p h1m)]
  field_simp [h1m.ne', h1p.ne']; ring

private lemma hypRadOfU_log_tanh {r : ℝ} (hr : 0 < r) :
    Real.log (Real.tanh (r / 2)) < 0 ∧ hypRadOfU (Real.log (Real.tanh (r / 2))) = r := by
  have ht_pos : 0 < Real.tanh (r / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have ht_lt1 : Real.tanh (r / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(r / 2))]
  refine ⟨Real.log_neg ht_pos ht_lt1, ?_⟩
  dsimp only [hypRadOfU]
  rw [Real.exp_log ht_pos, Real.tanh_eq_sinh_div_cosh]
  have hc_pos : 0 < Real.cosh (r / 2) := Real.cosh_pos _
  have hval : (1 + Real.sinh (r / 2) / Real.cosh (r / 2)) /
      (1 - Real.sinh (r / 2) / Real.cosh (r / 2)) = Real.exp r := by
    have hs : Real.cosh (r / 2) + Real.sinh (r / 2) = Real.exp (r / 2) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hd : Real.cosh (r / 2) - Real.sinh (r / 2) = Real.exp (-(r / 2)) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    field_simp [hc_pos.ne', (show Real.cosh (r / 2) - Real.sinh (r / 2) ≠ 0 by
      rw [hd]; exact (Real.exp_pos _).ne')]
    rw [hs, hd, ← Real.exp_add]; congr 1; ring
  rw [hval, Real.log_exp]

private lemma hypCoshLen_sq_sub_one_id1 (Θ ri rj : ℝ) :
    (hypCoshLen Θ ri rj) ^ 2 - 1 =
      (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj) ^ 2 +
        (Real.sin Θ * Real.sinh rj) ^ 2 := by
  dsimp only [hypCoshLen]
  have hci : (Real.cosh ri) ^ 2 - (Real.sinh ri) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ri
  have hcj : (Real.cosh rj) ^ 2 - (Real.sinh rj) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq rj
  have ht : (Real.sin Θ) ^ 2 + (Real.cos Θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq Θ
  nlinarith [mul_nonneg (sq_nonneg (Real.sinh ri)) (sq_nonneg (Real.sinh rj)),
    mul_nonneg (sq_nonneg (Real.cosh ri)) (sq_nonneg (Real.sinh rj)),
    mul_nonneg (sq_nonneg (Real.cosh ri)) (sq_nonneg (Real.cosh rj))]

private lemma hypCoshLen_sq_sub_one_id2 (Θ ri rj : ℝ) :
    (hypCoshLen Θ ri rj) ^ 2 - 1 =
      (Real.sinh rj * Real.cosh ri + Real.cos Θ * Real.cosh rj * Real.sinh ri) ^ 2 +
        (Real.sin Θ * Real.sinh ri) ^ 2 := by
  have hsym : hypCoshLen Θ ri rj = hypCoshLen Θ rj ri := by dsimp only [hypCoshLen]; ring
  rw [hsym]; exact hypCoshLen_sq_sub_one_id1 Θ rj ri

private lemma hypNum_id (Θ ri rj : ℝ) :
    Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj =
      Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj) := by
  dsimp only [hypCoshLen]
  have hci := Real.cosh_sq_sub_sinh_sq ri
  linear_combination Real.cosh rj * hci

private lemma hypSinhLen_pos {Θ ri rj : ℝ} (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) (hrj : 0 < rj) :
    0 < hypSinhLen Θ ri rj := by
  have hs : 0 < Real.sin Θ * Real.sinh rj :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ) (Real.sinh_pos_iff.mpr hrj)
  have hpos : 0 < (hypCoshLen Θ ri rj) ^ 2 - 1 := by
    rw [hypCoshLen_sq_sub_one_id1]; positivity
  exact Real.sqrt_pos.mpr hpos

private lemma hyp_cos_bounds {Θ ri rj : ℝ} (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hri : 0 < ri) (hrj : 0 < rj) :
    -1 < (Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) /
        (Real.sinh ri * hypSinhLen Θ ri rj) ∧
    (Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) /
        (Real.sinh ri * hypSinhLen Θ ri rj) < 1 := by
  have hsi : 0 < Real.sinh ri := Real.sinh_pos_iff.mpr hri
  have hsj : 0 < Real.sinh rj := Real.sinh_pos_iff.mpr hrj
  have hsl : 0 < hypSinhLen Θ ri rj := hypSinhLen_pos hΘ0 hΘπ hrj
  have hden : 0 < Real.sinh ri * hypSinhLen Θ ri rj := mul_pos hsi hsl
  have hsl_sq : (hypSinhLen Θ ri rj) ^ 2 = (hypCoshLen Θ ri rj) ^ 2 - 1 :=
    Real.sq_sqrt (by rw [hypCoshLen_sq_sub_one_id1]; positivity)
  have hdiff : (Real.sinh ri * hypSinhLen Θ ri rj) ^ 2 -
      (Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) ^ 2 =
      (Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by
    rw [hypNum_id, mul_pow, hsl_sq, hypCoshLen_sq_sub_one_id1]; ring
  have hpos_rhs : 0 < (Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 :=
    sq_pos_of_pos (mul_pos (mul_pos hsi hsj) (Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ))
  have hlt : (Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) ^ 2 <
      (Real.sinh ri * hypSinhLen Θ ri rj) ^ 2 := by linarith
  have habs := sq_lt_sq.mp hlt
  rw [abs_of_pos hden] at habs
  exact ⟨by rw [lt_div_iff₀ hden]; linarith [(abs_lt.mp habs).1],
         by rw [div_lt_iff₀ hden]; linarith [(abs_lt.mp habs).2]⟩

private lemma part3_base (Θ : ℝ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    (∀ t : ℝ, 0 < t → hypAngle Θ t t = equalRadiusAngle Θ t) ∧
    (∀ ri rj : ℝ, 0 < ri → 0 < rj →
      0 < hypAngle Θ ri rj ∧ hypAngle Θ ri rj < Real.pi ∧
      Real.sin (hypAngle Θ ri rj) = Real.sinh rj * Real.sin Θ / hypSinhLen Θ ri rj) ∧
    (∀ ui uj : ℝ, ui < 0 → uj < 0 →
      let ri := hypRadOfU ui
      let rj := hypRadOfU uj
      let cl := hypCoshLen Θ ri rj
      let sl := hypSinhLen Θ ri rj
      let sd := Real.sinh ri * Real.sinh rj * Real.sin Θ / sl
      HasDerivAt (fun x => hypAngle Θ (hypRadOfU x) rj) (-(cl * sd / sl)) ui ∧
      HasDerivAt (fun y => hypAngle Θ ri (hypRadOfU y)) (sd / sl) uj ∧
      0 < sd / sl ∧ sd / sl ≤ hypAngle Θ ri rj / Real.sin Θ ∧
      -(Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj) ≤ -(cl * sd / sl) ∧
      -(cl * sd / sl) < 0) := by
  have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ
  have h1c_pos : 0 < 1 + Real.cos Θ := by
    have : Real.cos Θ > -1 := by
      have := Real.cos_sq_add_sin_sq Θ; nlinarith [sq_pos_of_pos hsinΘ]
    linarith
  have hrng : ∀ ri rj : ℝ, 0 < ri → 0 < rj →
      0 < hypAngle Θ ri rj ∧ hypAngle Θ ri rj < Real.pi ∧
      Real.sin (hypAngle Θ ri rj) = Real.sinh rj * Real.sin Θ / hypSinhLen Θ ri rj := by
    intro ri rj hri hrj
    have hsi : 0 < Real.sinh ri := Real.sinh_pos_iff.mpr hri
    have hsj : 0 < Real.sinh rj := Real.sinh_pos_iff.mpr hrj
    have hsl : 0 < hypSinhLen Θ ri rj := hypSinhLen_pos hΘ0 hΘπ hrj
    have ⟨hlo, hhi⟩ := hyp_cos_bounds hΘ0 hΘπ hri hrj
    refine ⟨Real.arccos_pos.mpr hhi, Real.arccos_lt_pi.mpr hlo, ?_⟩
    dsimp only [hypAngle]
    rw [Real.sin_arccos]
    have hsl_sq : (hypSinhLen Θ ri rj) ^ 2 = (hypCoshLen Θ ri rj) ^ 2 - 1 :=
      Real.sq_sqrt (by rw [hypCoshLen_sq_sub_one_id1]; positivity)
    have h1 : 1 - ((Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) /
        (Real.sinh ri * hypSinhLen Θ ri rj)) ^ 2 =
        (Real.sinh rj * Real.sin Θ / hypSinhLen Θ ri rj) ^ 2 := by
      rw [hypNum_id]; field_simp [hsi.ne', hsl.ne']
      rw [hsl_sq, hypCoshLen_sq_sub_one_id1]; ring
    rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hsj.le hsinΘ.le) hsl.le)]
  have heq : ∀ t : ℝ, 0 < t → hypAngle Θ t t = equalRadiusAngle Θ t := by
    intro t ht
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hct : 0 < Real.cosh t := Real.cosh_pos t
    have hsl : 0 < hypSinhLen Θ t t := hypSinhLen_pos hΘ0 hΘπ ht
    have hnum_pos : 0 < Real.cosh t * hypCoshLen Θ t t - Real.cosh t := by
      rw [hypNum_id]
      rw [show Real.sinh t * Real.cosh t + Real.cos Θ * Real.cosh t * Real.sinh t =
        (1 + Real.cos Θ) * Real.sinh t * Real.cosh t by ring]
      positivity
    have hhyp_lt : hypAngle Θ t t < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (div_pos hnum_pos (mul_pos hst hsl))
    have htan_pos : 0 < Real.tan (Θ / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have heq_pos : 0 < equalRadiusAngle Θ t := Real.arctan_pos.mpr (div_pos htan_pos hct)
    have heq_lt : equalRadiusAngle Θ t < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hsin_sq_eq : (Real.sin (hypAngle Θ t t)) ^ 2 = (Real.sin (equalRadiusAngle Θ t)) ^ 2 := by
      rw [(hrng t t ht ht).2.2, (part1 Θ hΘ0 hΘπ).2.2.2.2 t, div_pow]
      have hsl_sq : (hypSinhLen Θ t t) ^ 2 =
          (Real.sinh t) ^ 2 * (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2) := by
        rw [hypSinhLen, Real.sq_sqrt (by rw [hypCoshLen_sq_sub_one_id1]; positivity),
          hypCoshLen_sq_sub_one_id1]
        have hsin_id : (Real.sin Θ) ^ 2 = 1 - (Real.cos Θ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq Θ]
        have hch : (Real.cosh t) ^ 2 = 1 + (Real.sinh t) ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq t]
        calc (Real.sinh t * Real.cosh t + Real.cos Θ * Real.cosh t * Real.sinh t) ^ 2 +
              (Real.sin Θ * Real.sinh t) ^ 2
            = (Real.sinh t) ^ 2 * ((1 + Real.cos Θ) ^ 2 * (Real.cosh t) ^ 2 + (Real.sin Θ) ^ 2) := by ring
          _ = (Real.sinh t) ^ 2 * (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2) := by
              rw [hch, hsin_id]; ring
      rw [hsl_sq]
      field_simp [hst.ne', h1c_pos.ne']
    have hs1_nn : 0 ≤ Real.sin (hypAngle Θ t t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hrng t t ht ht).1.le (hrng t t ht ht).2.1.le
    have hs2_nn : 0 ≤ Real.sin (equalRadiusAngle Θ t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi heq_pos.le (by linarith)
    have hsin_eq : Real.sin (hypAngle Θ t t) = Real.sin (equalRadiusAngle Θ t) := by
      nlinarith [hsin_sq_eq, hs1_nn, hs2_nn]
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [(hrng t t ht ht).1, Real.pi_pos], hhyp_lt.le⟩
      ⟨by linarith [heq_pos, Real.pi_pos], heq_lt.le⟩ hsin_eq
  have hvar : ∀ ui uj : ℝ, ui < 0 → uj < 0 →
      let ri := hypRadOfU ui
      let rj := hypRadOfU uj
      let cl := hypCoshLen Θ ri rj
      let sl := hypSinhLen Θ ri rj
      let sd := Real.sinh ri * Real.sinh rj * Real.sin Θ / sl
      HasDerivAt (fun x => hypAngle Θ (hypRadOfU x) rj) (-(cl * sd / sl)) ui ∧
      HasDerivAt (fun y => hypAngle Θ ri (hypRadOfU y)) (sd / sl) uj ∧
      0 < sd / sl ∧ sd / sl ≤ hypAngle Θ ri rj / Real.sin Θ ∧
      -(Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj) ≤ -(cl * sd / sl) ∧
      -(cl * sd / sl) < 0 := by
    intro ui uj hui huj ri rj cl sl sd
    have hri : 0 < ri := hypRadOfU_pos hui
    have hrj : 0 < rj := hypRadOfU_pos huj
    have hsi : 0 < Real.sinh ri := Real.sinh_pos_iff.mpr hri
    have hsj : 0 < Real.sinh rj := Real.sinh_pos_iff.mpr hrj
    have hsl : 0 < sl := hypSinhLen_pos hΘ0 hΘπ hrj
    have hsl_sq : sl ^ 2 = cl ^ 2 - 1 :=
      Real.sq_sqrt (by rw [hypCoshLen_sq_sub_one_id1]; positivity)
    have hcl_sq_pos : 0 < cl ^ 2 - 1 := by rw [← hsl_sq]; positivity
    have hsqrt_id : Real.sqrt (1 - ((Real.cosh ri * cl - Real.cosh rj) /
        (Real.sinh ri * sl)) ^ 2) = Real.sinh rj * Real.sin Θ / sl := by
      have h1 : 1 - ((Real.cosh ri * cl - Real.cosh rj) / (Real.sinh ri * sl)) ^ 2 =
          (Real.sinh rj * Real.sin Θ / sl) ^ 2 := by
        rw [hypNum_id]; field_simp [hsi.ne', hsl.ne']
        rw [hsl_sq, hypCoshLen_sq_sub_one_id1]; ring
      rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hsj.le hsinΘ.le) hsl.le)]
    have hcl_gt0 : 0 < cl := by
      dsimp only [cl, hypCoshLen]
      have hcos := abs_le.mp (Real.abs_cos_le_one Θ)
      have h1 : Real.sinh ri < Real.cosh ri := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-ri)]
      have h2 : Real.sinh rj < Real.cosh rj := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-rj)]
      have hprod : Real.sinh ri * Real.sinh rj < Real.cosh ri * Real.cosh rj :=
        mul_lt_mul'' h1 h2 hsi.le hsj.le
      nlinarith [mul_pos hsi hsj, hcos.1, hcos.2, hprod]
    have hci_sq := Real.cosh_sq_sub_sinh_sq ri
    have hcj_sq := Real.cosh_sq_sub_sinh_sq rj
    have htr := Real.sin_sq_add_cos_sq Θ
    have hdi : HasDerivAt (fun x => hypAngle Θ (hypRadOfU x) rj) (-(cl * sd / sl)) ui := by
      have hr : HasDerivAt hypRadOfU (Real.sinh ri) ui := hypRadOfU_deriv hui
      have hsr : HasDerivAt (fun x => Real.sinh (hypRadOfU x)) (Real.cosh ri * Real.sinh ri) ui :=
        hr.sinh
      have hcr : HasDerivAt (fun x => Real.cosh (hypRadOfU x)) (Real.sinh ri * Real.sinh ri) ui :=
        hr.cosh
      have hcl_d : HasDerivAt (fun x => hypCoshLen Θ (hypRadOfU x) rj)
          (Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj)) ui := by
        have := (hcr.mul_const (Real.cosh rj)).add ((hsr.const_mul (Real.cos Θ)).mul_const (Real.sinh rj))
        exact this.congr_deriv (by ring)
      have hsl_d : HasDerivAt (fun x => hypSinhLen Θ (hypRadOfU x) rj)
          (cl * (Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj)) / sl) ui := by
        have hsq_d := (hcl_d.pow 2).sub_const 1
        refine (hsq_d.sqrt hcl_sq_pos.ne').congr_deriv ?_
        dsimp only [Pi.pow_apply]; norm_num
        rw [show hypCoshLen Θ (hypRadOfU ui) rj = cl from rfl,
            show Real.sqrt (cl ^ 2 - 1) = sl from rfl]
        field_simp [hsl.ne']
      have hnum_d : HasDerivAt (fun x => Real.cosh (hypRadOfU x) * hypCoshLen Θ (hypRadOfU x) rj - Real.cosh rj)
          (Real.sinh ri * Real.sinh ri * cl + Real.cosh ri *
            (Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj))) ui :=
        (hcr.mul hcl_d).sub_const (Real.cosh rj)
      have hden_d : HasDerivAt (fun x => Real.sinh (hypRadOfU x) * hypSinhLen Θ (hypRadOfU x) rj)
          (Real.cosh ri * Real.sinh ri * sl + Real.sinh ri *
            (cl * (Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj)) / sl)) ui :=
        hsr.mul hsl_d
      have hc := hnum_d.div hden_d (mul_pos hsi hsl).ne'
      have ⟨hlo, hhi⟩ := hyp_cos_bounds hΘ0 hΘπ hri hrj
      refine ((Real.hasDerivAt_arccos (ne_of_gt hlo) (ne_of_lt hhi)).comp ui hc).congr_deriv ?_
      set cli := Real.sinh ri * (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj)
      have hcl_pi : Real.cosh ri * cl - Real.cosh rj = cli := by
        dsimp only [cl, hypCoshLen, cli]; linear_combination Real.cosh rj * hci_sq
      have hsl_diffi : Real.sinh ri ^ 2 * sl ^ 2 - cli ^ 2 =
          (Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by
        have h1 : sl ^ 2 = (Real.sinh ri * Real.cosh rj + Real.cos Θ * Real.cosh ri * Real.sinh rj) ^ 2 +
            (Real.sin Θ * Real.sinh rj) ^ 2 := by rw [hsl_sq, hypCoshLen_sq_sub_one_id1]
        rw [h1]; dsimp only [cli]; ring
      have hnum_id_i : (Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * sl ^ 2 -
          (Real.cosh ri * cl - Real.cosh rj) * (Real.cosh ri * sl ^ 2 + cl * cli) =
          cl * (Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by
        calc (Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * sl ^ 2 -
              (Real.cosh ri * cl - Real.cosh rj) * (Real.cosh ri * sl ^ 2 + cl * cli)
            = (Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * sl ^ 2 -
              cli * (Real.cosh ri * sl ^ 2 + cl * cli) := by rw [hcl_pi]
          _ = cl * (Real.sinh ri ^ 2 * sl ^ 2 - cli ^ 2) := by ring
          _ = cl * (Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by rw [hsl_diffi]
      have hquot :
          ((Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) *
              (Real.cosh ri * Real.sinh ri * sl + Real.sinh ri * (cl * cli / sl))) /
            (Real.sinh ri * sl) ^ 2 =
          cl * Real.sinh ri * (Real.sinh rj * Real.sin Θ) ^ 2 / sl ^ 3 := by
        have h1 : (Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) *
              (Real.cosh ri * Real.sinh ri * sl + Real.sinh ri * (cl * cli / sl)) =
            Real.sinh ri * ((Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * sl ^ 2 -
              (Real.cosh ri * cl - Real.cosh rj) * (Real.cosh ri * sl ^ 2 + cl * cli)) / sl := by
          field_simp [hsl.ne']
        rw [h1, hnum_id_i]; field_simp [hsi.ne', hsl.ne']
      change -(1 / Real.sqrt (1 - ((Real.cosh ri * cl - Real.cosh rj) / (Real.sinh ri * sl)) ^ 2)) *
          (((Real.sinh ri * Real.sinh ri * cl + Real.cosh ri * cli) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) *
              (Real.cosh ri * Real.sinh ri * sl + Real.sinh ri * (cl * cli / sl))) /
            (Real.sinh ri * sl) ^ 2) = -(cl * sd / sl)
      rw [hsqrt_id, hquot]; dsimp only [sd]; field_simp [hsi.ne', hsj.ne', hsl.ne', hsinΘ.ne']
    have hdj : HasDerivAt (fun y => hypAngle Θ ri (hypRadOfU y)) (sd / sl) uj := by
      have hr : HasDerivAt hypRadOfU (Real.sinh rj) uj := hypRadOfU_deriv huj
      have hsr : HasDerivAt (fun y => Real.sinh (hypRadOfU y)) (Real.cosh rj * Real.sinh rj) uj :=
        hr.sinh
      have hcr : HasDerivAt (fun y => Real.cosh (hypRadOfU y)) (Real.sinh rj * Real.sinh rj) uj :=
        hr.cosh
      have hcl_d : HasDerivAt (fun y => hypCoshLen Θ ri (hypRadOfU y))
          (Real.sinh rj * (Real.cosh ri * Real.sinh rj + Real.cos Θ * Real.sinh ri * Real.cosh rj)) uj := by
        have := (hcr.const_mul (Real.cosh ri)).add (hsr.const_mul (Real.cos Θ * Real.sinh ri))
        exact this.congr_deriv (by ring)
      have hsl_d : HasDerivAt (fun y => hypSinhLen Θ ri (hypRadOfU y))
          (cl * (Real.sinh rj * (Real.cosh ri * Real.sinh rj + Real.cos Θ * Real.sinh ri * Real.cosh rj)) / sl) uj := by
        have hsq_d := (hcl_d.pow 2).sub_const 1
        refine (hsq_d.sqrt hcl_sq_pos.ne').congr_deriv ?_
        dsimp only [Pi.pow_apply]; norm_num
        rw [show hypCoshLen Θ ri (hypRadOfU uj) = cl from rfl,
            show Real.sqrt (cl ^ 2 - 1) = sl from rfl]
        field_simp [hsl.ne']
      have hnum_d : HasDerivAt (fun y => Real.cosh ri * hypCoshLen Θ ri (hypRadOfU y) - Real.cosh (hypRadOfU y))
          (Real.cosh ri * (Real.sinh rj * (Real.cosh ri * Real.sinh rj + Real.cos Θ * Real.sinh ri * Real.cosh rj)) -
            Real.sinh rj * Real.sinh rj) uj :=
        (hcl_d.const_mul (Real.cosh ri)).sub hcr
      have hden_d : HasDerivAt (fun y => Real.sinh ri * hypSinhLen Θ ri (hypRadOfU y))
          (Real.sinh ri * (cl * (Real.sinh rj * (Real.cosh ri * Real.sinh rj + Real.cos Θ * Real.sinh ri * Real.cosh rj)) / sl)) uj :=
        hsl_d.const_mul (Real.sinh ri)
      have hc := hnum_d.div hden_d (mul_pos hsi hsl).ne'
      have ⟨hlo, hhi⟩ := hyp_cos_bounds hΘ0 hΘπ hri hrj
      refine ((Real.hasDerivAt_arccos (ne_of_gt hlo) (ne_of_lt hhi)).comp uj hc).congr_deriv ?_
      set clj := Real.sinh rj * (Real.cosh ri * Real.sinh rj + Real.cos Θ * Real.sinh ri * Real.cosh rj)
      have hcl_pj : Real.cosh rj * cl - Real.cosh ri = clj := by
        dsimp only [cl, hypCoshLen, clj]; linear_combination Real.cosh ri * hcj_sq
      have hsl_diffj : clj ^ 2 - Real.sinh rj ^ 2 * sl ^ 2 =
          -(Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by
        have h1 : sl ^ 2 = (Real.sinh rj * Real.cosh ri + Real.cos Θ * Real.cosh rj * Real.sinh ri) ^ 2 +
            (Real.sin Θ * Real.sinh ri) ^ 2 := by rw [hsl_sq, hypCoshLen_sq_sub_one_id2]
        rw [h1]; dsimp only [clj]; ring
      have hnum_id_j : (Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * sl ^ 2 -
          (Real.cosh ri * cl - Real.cosh rj) * cl * clj =
          -(Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := by
        calc (Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * sl ^ 2 -
              (Real.cosh ri * cl - Real.cosh rj) * cl * clj
            = clj * (Real.cosh rj * cl - Real.cosh ri) - Real.sinh rj ^ 2 * sl ^ 2 := by
                linear_combination Real.cosh ri * clj * hsl_sq
          _ = clj ^ 2 - Real.sinh rj ^ 2 * sl ^ 2 := by rw [hcl_pj]; ring
          _ = -(Real.sinh ri * Real.sinh rj * Real.sin Θ) ^ 2 := hsl_diffj
      have hquot :
          ((Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) * (Real.sinh ri * (cl * clj / sl))) /
            (Real.sinh ri * sl) ^ 2 =
          -(Real.sinh ri * (Real.sinh rj * Real.sin Θ) ^ 2 / sl ^ 3) := by
        have h1 : (Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) * (Real.sinh ri * (cl * clj / sl)) =
            Real.sinh ri * ((Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * sl ^ 2 -
              (Real.cosh ri * cl - Real.cosh rj) * cl * clj) / sl := by
          field_simp [hsl.ne']
        rw [h1, hnum_id_j]; field_simp [hsi.ne', hsl.ne']
      change -(1 / Real.sqrt (1 - ((Real.cosh ri * cl - Real.cosh rj) / (Real.sinh ri * sl)) ^ 2)) *
          (((Real.cosh ri * clj - Real.sinh rj * Real.sinh rj) * (Real.sinh ri * sl) -
            (Real.cosh ri * cl - Real.cosh rj) * (Real.sinh ri * (cl * clj / sl))) /
            (Real.sinh ri * sl) ^ 2) = sd / sl
      rw [hsqrt_id, hquot]; dsimp only [sd]; field_simp [hsi.ne', hsj.ne', hsl.ne', hsinΘ.ne']
    have hsd_pos : 0 < sd / sl := by dsimp only [sd]; positivity
    have hsd_le : sd / sl ≤ hypAngle Θ ri rj / Real.sin Θ := by
      have hsin_eq := (hrng ri rj hri hrj).2.2
      have hsi_sin_le : Real.sinh ri * Real.sin Θ ≤ sl := by
        have hsq : (Real.sinh ri * Real.sin Θ) ^ 2 ≤ sl ^ 2 := by
          rw [hsl_sq, hypCoshLen_sq_sub_one_id2]; nlinarith [sq_nonneg (Real.sinh rj * Real.cosh ri + Real.cos Θ * Real.cosh rj * Real.sinh ri)]
        nlinarith [mul_pos hsi hsinΘ, hsl]
      have hsin_le : Real.sin (hypAngle Θ ri rj) ≤ hypAngle Θ ri rj :=
        Real.sin_le (hrng ri rj hri hrj).1.le
      rw [show sd / sl = (Real.sinh ri / sl) * Real.sin (hypAngle Θ ri rj) by
        dsimp only [sd]; rw [hsin_eq]; ring]
      calc (Real.sinh ri / sl) * Real.sin (hypAngle Θ ri rj)
          ≤ (Real.sinh ri / sl) * hypAngle Θ ri rj :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ ≤ (1 / Real.sin Θ) * hypAngle Θ ri rj := by
            refine mul_le_mul_of_nonneg_right ?_ (hrng ri rj hri hrj).1.le
            rw [div_le_div_iff₀ hsl hsinΘ]; linarith
        _ = hypAngle Θ ri rj / Real.sin Θ := by ring
    have hcl_le : cl ≤ Real.cosh (ri + rj) := by
      rw [Real.cosh_add]; dsimp only [cl, hypCoshLen]
      nlinarith [Real.cos_le_one Θ, mul_pos hsi hsj]
    have hkey3 : -(Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj) ≤ -(cl * sd / sl) := by
      have : cl * (sd / sl) ≤ Real.cosh (ri + rj) * (hypAngle Θ ri rj / Real.sin Θ) :=
        mul_le_mul hcl_le hsd_le hsd_pos.le (Real.cosh_pos _).le
      linarith [show cl * sd / sl = cl * (sd / sl) by ring,
                show Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj =
                  Real.cosh (ri + rj) * (hypAngle Θ ri rj / Real.sin Θ) by ring]
    exact ⟨hdi, hdj, hsd_pos, hsd_le, hkey3, by
      have hp : 0 < cl * sd / sl := div_pos (mul_pos hcl_gt0 (by dsimp only [sd]; positivity)) hsl
      linarith⟩
  exact ⟨heq, hrng, hvar⟩

private lemma part3 (Θ : ℝ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    (∀ t : ℝ, 0 < t → hypAngle Θ t t = equalRadiusAngle Θ t) ∧
    (∀ ri rj : ℝ, 0 < ri → 0 < rj →
      0 < hypAngle Θ ri rj ∧ hypAngle Θ ri rj < Real.pi ∧
      Real.sin (hypAngle Θ ri rj) = Real.sinh rj * Real.sin Θ / hypSinhLen Θ ri rj) ∧
    (∀ ui uj : ℝ, ui < 0 → uj < 0 →
      let ri := hypRadOfU ui
      let rj := hypRadOfU uj
      let cl := hypCoshLen Θ ri rj
      let sl := hypSinhLen Θ ri rj
      let sd := Real.sinh ri * Real.sinh rj * Real.sin Θ / sl
      HasDerivAt (fun x => hypAngle Θ (hypRadOfU x) rj) (-(cl * sd / sl)) ui ∧
      HasDerivAt (fun y => hypAngle Θ ri (hypRadOfU y)) (sd / sl) uj ∧
      0 < sd / sl ∧ sd / sl ≤ hypAngle Θ ri rj / Real.sin Θ ∧
      -(Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj) ≤ -(cl * sd / sl) ∧
      -(cl * sd / sl) < 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ ri rj : ℝ, L < ri → 0 < rj → hypAngle Θ ri rj < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, δ < 0 ∧
      ∀ ui uj : ℝ, δ < ui → ui < 0 → uj < 0 →
        hypAngle Θ (hypRadOfU ui) (hypRadOfU uj) < ε) ∧
    (∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
      ∀ ri uj uj' : ℝ, 0 < ri → uj < 0 → uj' < 0 → |uj' - uj| ≤ ε →
        hypAngle Θ ri (hypRadOfU uj') ≤ C * hypAngle Θ ri (hypRadOfU uj)) ∧
    (∀ ri rj : ℝ, 0 < ri → 0 < rj →
      (ri ≤ rj → hypAngle Θ ri ri ≤ hypAngle Θ ri rj ∧ hypAngle Θ rj rj ≤ hypAngle Θ ri rj) ∧
      (rj ≤ ri → hypAngle Θ ri rj ≤ hypAngle Θ ri ri ∧ hypAngle Θ ri rj ≤ hypAngle Θ rj rj)) := by
  have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ
  obtain ⟨heq, hrng, hvar⟩ := part3_base Θ hΘ0 hΘπ
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ ri rj : ℝ, L < ri → 0 < rj → hypAngle Θ ri rj < ε := by
    intro ε hε
    have hgap : 0 < 1 - |Real.cos Θ| := by
      have hsq : (Real.cos Θ) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq Θ, sq_pos_of_pos hsinΘ]
      have := sq_lt_sq.mp (by simpa using hsq : |Real.cos Θ| ^ 2 < (1 : ℝ) ^ 2)
      have habs : |Real.cos Θ| < 1 := by rwa [abs_abs, abs_one] at this
      linarith
    let M : ℝ := max 2 (max (2 / (1 - |Real.cos Θ|))
      (2 * Real.pi * Real.sin Θ / ((1 - |Real.cos Θ|) * ε) + 1))
    let L : ℝ := Real.log (2 * M) + Real.log ((1 + |Real.cos Θ|) / (1 - |Real.cos Θ|)) + 1
    have hL_pos : 0 < L := by
      have hM : 2 ≤ M := le_max_left _ _
      have h1 : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
      have h2 : 0 ≤ Real.log ((1 + |Real.cos Θ|) / (1 - |Real.cos Θ|)) :=
        Real.log_nonneg ((one_le_div hgap).mpr (by linarith [abs_nonneg (Real.cos Θ)]))
      linarith
    refine ⟨L, hL_pos, fun ri rj hriL hrj => ?_⟩
    have hri : 0 < ri := lt_trans hL_pos hriL
    have hsi : 0 < Real.sinh ri := Real.sinh_pos_iff.mpr hri
    have hsj : 0 < Real.sinh rj := Real.sinh_pos_iff.mpr hrj
    have hci : 0 < Real.cosh ri := Real.cosh_pos ri
    have hcj : 1 ≤ Real.cosh rj := Real.one_le_cosh rj
    have hci_gt : M < Real.cosh ri := by
      have h1 : 2 * M < Real.exp ri := by
        calc 2 * M = Real.exp (Real.log (2 * M)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ri := Real.exp_lt_exp.mpr (by
              have : 0 ≤ Real.log ((1 + |Real.cos Θ|) / (1 - |Real.cos Θ|)) :=
                Real.log_nonneg ((one_le_div hgap).mpr (by linarith [abs_nonneg (Real.cos Θ)]))
              linarith)
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-ri)]
    have htan_gt : |Real.cos Θ| * Real.cosh ri < Real.sinh ri := by
      have h2r : (1 + |Real.cos Θ|) / (1 - |Real.cos Θ|) < Real.exp (2 * ri) := by
        calc (1 + |Real.cos Θ|) / (1 - |Real.cos Θ|)
            = Real.exp (Real.log ((1 + |Real.cos Θ|) / (1 - |Real.cos Θ|))) :=
              (Real.exp_log (div_pos (by linarith [abs_nonneg (Real.cos Θ)]) hgap)).symm
          _ < Real.exp (2 * ri) := Real.exp_lt_exp.mpr (by
              have hM : 2 ≤ M := le_max_left _ _
              have : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
              linarith)
      have hmul : (1 + |Real.cos Θ|) * Real.exp (-ri) < (1 - |Real.cos Θ|) * Real.exp ri := by
        have := (div_lt_iff₀ hgap).mp h2r
        have hpos := Real.exp_pos (-ri)
        have : (1 + |Real.cos Θ|) * Real.exp (-ri) < Real.exp (2 * ri) * (1 - |Real.cos Θ|) * Real.exp (-ri) :=
          mul_lt_mul_of_pos_right this hpos
        rw [show Real.exp (2 * ri) * (1 - |Real.cos Θ|) * Real.exp (-ri) =
          (1 - |Real.cos Θ|) * (Real.exp (2 * ri) * Real.exp (-ri)) by ring, ← Real.exp_add,
          show 2 * ri + -ri = ri by ring] at this
        exact this
      rw [Real.sinh_eq, Real.cosh_eq]; linarith
    have hnum_pos : 0 < Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj := by
      rw [hypNum_id]
      have h1 : Real.sinh rj < Real.cosh rj := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-rj)]
      have h2 : -(|Real.cos Θ| * Real.cosh ri) ≤ Real.cos Θ * Real.cosh ri := by
        have := (abs_le.mp (le_refl |Real.cos Θ|)).1; nlinarith
      exact mul_pos hsi (by nlinarith [htan_gt, h1, h2])
    have hsl : 0 < hypSinhLen Θ ri rj := hypSinhLen_pos hΘ0 hΘπ hrj
    have hlt_pi2 : hypAngle Θ ri rj < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (div_pos hnum_pos (mul_pos hsi hsl))
    have hmul_le : 2 / Real.pi * hypAngle Θ ri rj ≤ Real.sin (hypAngle Θ ri rj) :=
      Real.mul_le_sin (hrng ri rj hri hrj).1.le hlt_pi2.le
    let cl := hypCoshLen Θ ri rj
    let sl := hypSinhLen Θ ri rj
    have hcl_lb : (1 - |Real.cos Θ|) * Real.cosh ri * Real.cosh rj ≤ cl := by
      dsimp only [cl, hypCoshLen]
      have h1 : Real.sinh ri ≤ Real.cosh ri := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-ri)]
      have h2 : Real.sinh rj ≤ Real.cosh rj := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-rj)]
      have h3 : -|Real.cos Θ| ≤ Real.cos Θ := neg_abs_le _
      have h4 : -(|Real.cos Θ| * (Real.cosh ri * Real.cosh rj)) ≤
          Real.cos Θ * (Real.sinh ri * Real.sinh rj) := by
        have hpos_p : Real.sinh ri * Real.sinh rj ≤ Real.cosh ri * Real.cosh rj :=
          mul_le_mul h1 h2 hsj.le hci.le
        have h5 : -(|Real.cos Θ| * (Real.sinh ri * Real.sinh rj)) ≤
            Real.cos Θ * (Real.sinh ri * Real.sinh rj) := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right h3 (mul_pos hsi hsj).le
        have h6 : |Real.cos Θ| * (Real.sinh ri * Real.sinh rj) ≤
            |Real.cos Θ| * (Real.cosh ri * Real.cosh rj) :=
          mul_le_mul_of_nonneg_left hpos_p (abs_nonneg _)
        linarith
      linarith
    have hcl_ge2 : 2 ≤ cl := by
      have h1 : 2 / (1 - |Real.cos Θ|) ≤ Real.cosh ri :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hci_gt.le
      have h2 : 2 ≤ (1 - |Real.cos Θ|) * Real.cosh ri := by
        have := (div_le_iff₀ hgap).mp h1; linarith
      have h2_le : 2 ≤ (1 - |Real.cos Θ|) * Real.cosh ri * Real.cosh rj := by
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ ((1 - |Real.cos Θ|) * Real.cosh ri) * Real.cosh rj :=
              mul_le_mul h2 hcj (by norm_num) (by linarith)
      exact le_trans h2_le hcl_lb
    have hsl_lb : (1 / 2 : ℝ) * (1 - |Real.cos Θ|) * Real.cosh ri * Real.sinh rj ≤ sl := by
      have hsq : ((1 / 2 : ℝ) * cl) ^ 2 ≤ cl ^ 2 - 1 := by
        nlinarith [hcl_ge2]
      have hhalf : (1 / 2 : ℝ) * cl ≤ sl := by
        calc (1 / 2 : ℝ) * cl
            = Real.sqrt (((1 / 2 : ℝ) * cl) ^ 2) :=
              (Real.sqrt_sq (by linarith [hcl_ge2])).symm
          _ ≤ Real.sqrt (cl ^ 2 - 1) := Real.sqrt_le_sqrt hsq
      have hsr_le : Real.sinh rj ≤ Real.cosh rj := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-rj)]
      calc (1 / 2 : ℝ) * (1 - |Real.cos Θ|) * Real.cosh ri * Real.sinh rj
          ≤ (1 / 2 : ℝ) * (1 - |Real.cos Θ|) * Real.cosh ri * Real.cosh rj :=
            mul_le_mul_of_nonneg_left hsr_le (by positivity)
        _ = (1 / 2 : ℝ) * ((1 - |Real.cos Θ|) * Real.cosh ri * Real.cosh rj) := by ring
        _ ≤ (1 / 2 : ℝ) * cl := by linarith [hcl_lb]
        _ ≤ sl := hhalf
    have hsin_lt : Real.sin (hypAngle Θ ri rj) < 2 / Real.pi * ε := by
      rw [(hrng ri rj hri hrj).2.2]
      have hden_pos : 0 < (1 / 2 : ℝ) * (1 - |Real.cos Θ|) * Real.cosh ri * Real.sinh rj := by
        positivity
      calc Real.sinh rj * Real.sin Θ / sl
          ≤ Real.sinh rj * Real.sin Θ /
              ((1 / 2 : ℝ) * (1 - |Real.cos Θ|) * Real.cosh ri * Real.sinh rj) :=
            div_le_div_of_nonneg_left (mul_pos hsj hsinΘ).le hden_pos hsl_lb
        _ = 2 * Real.sin Θ / ((1 - |Real.cos Θ|) * Real.cosh ri) := by
            field_simp [hsj.ne', hgap.ne', hci.ne']
        _ < 2 / Real.pi * ε := by
            have hbound : 2 * Real.pi * Real.sin Θ / ((1 - |Real.cos Θ|) * ε) < Real.cosh ri := by
              have hA := le_max_right (2 / (1 - |Real.cos Θ|))
                (2 * Real.pi * Real.sin Θ / ((1 - |Real.cos Θ|) * ε) + 1)
              have hB := le_max_right 2 (max (2 / (1 - |Real.cos Θ|))
                (2 * Real.pi * Real.sin Θ / ((1 - |Real.cos Θ|) * ε) + 1))
              linarith [hci_gt]
            rw [show (2 : ℝ) / Real.pi * ε = 2 * ε / Real.pi by ring,
                div_lt_div_iff₀ (mul_pos hgap hci) Real.pi_pos]
            have h1 := (div_lt_iff₀ (mul_pos hgap hε)).mp hbound
            have hpos : 0 < (1 - |Real.cos Θ|) * Real.cosh ri * ε := by positivity
            linarith [h1, hpos]
    have hpi_pos := Real.pi_pos
    have : 2 / Real.pi * hypAngle Θ ri rj < 2 / Real.pi * ε := lt_of_le_of_lt hmul_le hsin_lt
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hdec_u : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, δ < 0 ∧
      ∀ ui uj : ℝ, δ < ui → ui < 0 → uj < 0 →
        hypAngle Θ (hypRadOfU ui) (hypRadOfU uj) < ε := by
    intro ε hε
    obtain ⟨L, hL_pos, hL⟩ := hdec ε hε
    let δ : ℝ := Real.log (Real.tanh (L / 2))
    have ⟨hδ_neg, hδ_eq⟩ := hypRadOfU_log_tanh hL_pos
    refine ⟨δ, hδ_neg, fun ui uj hdu hui huj => ?_⟩
    have hmono : L < hypRadOfU ui := by
      rw [← hδ_eq]
      have hd : ∀ x : ℝ, x < 0 → 0 < deriv hypRadOfU x := fun x hx => by
        rw [(hypRadOfU_deriv hx).deriv]; exact Real.sinh_pos_iff.mpr (hypRadOfU_pos hx)
      have hsm : StrictMonoOn hypRadOfU (Set.Iio 0) :=
        strictMonoOn_of_deriv_pos (convex_Iio 0)
          (fun x hx => (hypRadOfU_deriv hx).continuousAt.continuousWithinAt)
          (fun x hx => hd x (by simpa [interior_Iio] using hx))
      exact hsm hδ_neg hui hdu
    exact hL _ _ hmono (hypRadOfU_pos huj)
  have hstab : ∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
      ∀ ri uj uj' : ℝ, 0 < ri → uj < 0 → uj' < 0 → |uj' - uj| ≤ ε →
        hypAngle Θ ri (hypRadOfU uj') ≤ C * hypAngle Θ ri (hypRadOfU uj) := by
    intro C hC
    let C₀ : ℝ := 1 / Real.sin Θ
    have hC0_pos : 0 < C₀ := div_pos one_pos hsinΘ
    let ε : ℝ := Real.log C / C₀
    refine ⟨ε, div_pos (Real.log_pos hC) hC0_pos, fun ri uj uj' hri huj huj' hdiff => ?_⟩
    let ui : ℝ := Real.log (Real.tanh (ri / 2))
    have ⟨hui, hrui⟩ := hypRadOfU_log_tanh hri
    let f : ℝ → ℝ := fun y => Real.log (hypAngle Θ ri (hypRadOfU y))
    have hdiff_bd : ∀ y ∈ Set.Iio (0 : ℝ), DifferentiableAt ℝ f y ∧ ‖deriv f y‖ ≤ C₀ := fun y hy => by
      obtain ⟨_, hdj, h3, h4, _, _⟩ := hvar ui y hui hy
      rw [hrui] at hdj h3 h4
      have hpos := (hrng ri (hypRadOfU y) hri (hypRadOfU_pos hy)).1
      have hlog_d := hdj.log hpos.ne'
      refine ⟨hlog_d.differentiableAt, ?_⟩
      rw [hlog_d.deriv, Real.norm_eq_abs, abs_of_pos (div_pos h3 hpos), div_le_iff₀ hpos]
      dsimp only [C₀]; rw [one_div_mul_eq_div]; exact h4
    have hstep : |f uj' - f uj| ≤ C₀ * |uj' - uj| := by
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f) (s := Set.Iio 0)
          (fun y hy => (hdiff_bd y hy).1.hasDerivAt.hasDerivWithinAt)
          (fun y hy => (hdiff_bd y hy).2)
          (convex_Iio 0) huj huj'
    have hle : f uj' - f uj ≤ Real.log C := by
      have h1 : C₀ * |uj' - uj| ≤ Real.log C := by
        calc C₀ * |uj' - uj| ≤ C₀ * ε := mul_le_mul_of_nonneg_left hdiff hC0_pos.le
          _ = Real.log C := by dsimp only [ε]; field_simp [hC0_pos.ne']
      linarith [(abs_le.mp hstep).2]
    have hp1 := (hrng ri (hypRadOfU uj) hri (hypRadOfU_pos huj)).1
    have hp2 := (hrng ri (hypRadOfU uj') hri (hypRadOfU_pos huj')).1
    have hlog_le : Real.log (hypAngle Θ ri (hypRadOfU uj')) ≤
        Real.log (C * hypAngle Θ ri (hypRadOfU uj)) := by
      rw [Real.log_mul (by linarith) hp1.ne']; exact by linarith
    exact (Real.log_le_log_iff hp2 (mul_pos (by linarith) hp1)).mp hlog_le
  have hcomp : ∀ ri rj : ℝ, 0 < ri → 0 < rj →
      (ri ≤ rj → hypAngle Θ ri ri ≤ hypAngle Θ ri rj ∧ hypAngle Θ rj rj ≤ hypAngle Θ ri rj) ∧
      (rj ≤ ri → hypAngle Θ ri rj ≤ hypAngle Θ ri ri ∧ hypAngle Θ ri rj ≤ hypAngle Θ rj rj) := by
    intro ri rj hri hrj
    have ⟨hui, hrui⟩ := hypRadOfU_log_tanh hri
    have ⟨huj, hruj⟩ := hypRadOfU_log_tanh hrj
    have hmono_j : MonotoneOn (fun y => hypAngle Θ ri (hypRadOfU y)) (Set.Iio 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0)
        (fun y hy => by
          have hv := (hvar _ y hui hy).2.1; rw [hrui] at hv; exact hv.continuousAt.continuousWithinAt)
        (fun y hy => by
          have hy' : y < 0 := by simpa [interior_Iio] using hy
          have hv := (hvar _ y hui hy').2.1; rw [hrui] at hv; exact hv.hasDerivWithinAt)
        (fun y hy => by
          have hy' : y < 0 := by simpa [interior_Iio] using hy
          have hv := (hvar _ y hui hy').2.2.1.le; rw [hrui] at hv; exact hv)
    have hanti_i : AntitoneOn (fun x => hypAngle Θ (hypRadOfU x) rj) (Set.Iio 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iio 0)
        (fun x hx => by
          have hv := (hvar x _ hx huj).1; rw [hruj] at hv; exact hv.continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx' : x < 0 := by simpa [interior_Iio] using hx
          have hv := (hvar x _ hx' huj).1; rw [hruj] at hv; exact hv.hasDerivWithinAt)
        (fun x hx => by
          have hx' : x < 0 := by simpa [interior_Iio] using hx
          have hv := (hvar x _ hx' huj).2.2.2.2.2.le; rw [hruj] at hv; exact hv)
    have htanh_mono : ∀ a b : ℝ, 0 < a → a ≤ b →
        Real.log (Real.tanh (a / 2)) ≤ Real.log (Real.tanh (b / 2)) := by
      intro a b ha hab
      have hta : 0 < Real.tanh (a / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
      have htb : Real.tanh (a / 2) ≤ Real.tanh (b / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
        have : Real.sinh (b / 2 - a / 2) ≥ 0 := Real.sinh_nonneg_iff.mpr (by linarith)
        rw [Real.sinh_sub] at this; linarith
      exact Real.log_le_log hta htb
    constructor
    · intro hle
      have hu_le := htanh_mono ri rj hri hle
      refine ⟨by simpa [hrui, hruj] using hmono_j hui huj hu_le,
              by simpa [hrui, hruj] using hanti_i hui huj hu_le⟩
    · intro hle
      have hu_le := htanh_mono rj ri hrj hle
      refine ⟨by simpa [hrui, hruj] using hmono_j huj hui hu_le,
              by simpa [hrui, hruj] using hanti_i huj hui hu_le⟩
  exact ⟨heq, hrng, hvar, hdec, hdec_u, hstab, hcomp⟩

/-! ### Part 4: Maximum principle for infinite locally finite connected graphs -/

private lemma finite_ball_clean {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (v₀ : V) (R : ℕ) :
    ∃ B : Finset V, ∀ v : V, G.dist v v₀ ≤ R ↔ v ∈ B := by
  classical
  induction R with
  | zero =>
    refine ⟨{v₀}, fun v => ?_⟩
    rw [Finset.mem_singleton, Nat.le_zero, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    exact ⟨fun h => h.resolve_right (not_not.mpr (hconn v v₀)), fun h => Or.inl h⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B ∪ B.biUnion (fun w => G.neighborFinset w), fun v => ?_⟩
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hv
      by_cases hle : G.dist v v₀ ≤ k
      · exact Or.inl ((hB v).mp hle)
      · right
        have heq : G.dist v v₀ = k + 1 := by omega
        obtain ⟨p, hp⟩ := (hconn v v₀).exists_walk_length_eq_dist
        rw [heq] at hp
        match p with
        | .nil => simp at hp
        | .cons (v := w) hadj q =>
          refine ⟨w, (hB w).mp ?_, by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm⟩
          have hq : q.length = k := by simp at hp; omega
          exact le_trans (SimpleGraph.dist_le q) hq.le
    · rintro (hmem | ⟨w, hw, hadj⟩)
      · exact le_trans ((hB v).mpr hmem) (Nat.le_succ k)
      · have hdw : G.dist w v₀ ≤ k := (hB w).mpr hw
        have hadj' : G.Adj v w := (G.mem_neighborFinset w v).mp hadj |>.symm
        obtain ⟨q, hq⟩ := (hconn w v₀).exists_walk_length_eq_dist
        calc G.dist v v₀ ≤ (SimpleGraph.Walk.cons hadj' q).length := SimpleGraph.dist_le _
          _ = G.dist w v₀ + 1 := by simp [hq]
          _ ≤ k + 1 := by omega

private lemma max_prin_zero {V : Type} [Nonempty V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (hconn : G.Connected) (T : ℝ)
    (ω : V → V → ℝ → ℝ) (C : ℝ) (f g : V → ℝ → ℝ)
    (hT : 0 < T)
    (hω_nn : ∀ i j t, t ∈ Set.Icc 0 T → 0 ≤ ω i j t)
    (hω_bd : ∀ i t, t ∈ Set.Icc 0 T → ∑ j ∈ G.neighborFinset i, ω i j t < C)
    (hg_np : ∀ i t, t ∈ Set.Icc 0 T → g i t ≤ 0)
    (hf_bd : ∃ M : ℝ, ∀ i t, t ∈ Set.Icc 0 T → |f i t| ≤ M)
    (hf_cont : ∀ i, ContinuousOn (f i) (Set.Icc 0 T))
    (hf_deriv : ∀ i t, t ∈ Set.Ioc 0 T → HasDerivAt (f i) (deriv (f i) t) t)
    (hode : ∀ i t, t ∈ Set.Ioc 0 T →
      deriv (f i) t ≤ graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t)
    (hf0 : ∀ i, f i 0 ≤ 0) :
    ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ 0 := by
  classical
  obtain ⟨M, hM⟩ := hf_bd
  have hM_nn : 0 ≤ M := by
    let v₀ : V := Classical.arbitrary V
    exact le_trans (abs_nonneg _) (hM v₀ 0 ⟨le_rfl, hT.le⟩)
  have hC_pos : 0 < C := by
    let v₀ : V := Classical.arbitrary V
    have h1 := hω_bd v₀ 0 ⟨le_rfl, hT.le⟩
    have h2 : 0 ≤ ∑ j ∈ G.neighborFinset v₀, ω v₀ j 0 :=
      Finset.sum_nonneg (fun j _ => hω_nn v₀ j 0 ⟨le_rfl, hT.le⟩)
    linarith
  let v₀ : V := Classical.arbitrary V
  intro i₁ t₁ ht₁
  suffices hδ_le : ∀ δ : ℝ, 0 < δ → f i₁ t₁ - δ * (G.dist i₁ v₀ : ℝ) - C * δ * t₁ ≤ 0 by
    by_contra hpos
    push_neg at hpos
    let δ : ℝ := f i₁ t₁ / (2 * ((G.dist i₁ v₀ : ℝ) + C * t₁ + 1))
    have hden : 0 < 2 * ((G.dist i₁ v₀ : ℝ) + C * t₁ + 1) := by
      have := ht₁.1; positivity
    have hδ : 0 < δ := div_pos hpos hden
    have := hδ_le δ hδ
    have hsub : δ * ((G.dist i₁ v₀ : ℝ) + C * t₁) < f i₁ t₁ := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [hpos]
    linarith
  intro δ hδ
  let fδ : V → ℝ → ℝ := fun i t => f i t - δ * (G.dist i v₀ : ℝ) - C * δ * t
  let R : ℕ := Nat.ceil (M / δ)
  obtain ⟨B, hB⟩ := finite_ball_clean G hconn v₀ R
  have hB_ne : B.Nonempty := ⟨v₀, (hB v₀).mp (by simp)⟩
  have hmax_t : ∀ v : V, ∃ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, fδ v s ≤ fδ v t := fun v => by
    have hcont : ContinuousOn (fδ v) (Set.Icc 0 T) :=
      ((hf_cont v).sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
    exact isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hcont |>.imp fun t ⟨ht, hmax⟩ => ⟨ht, hmax⟩
  choose tmax htmax_mem htmax_le using hmax_t
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := B.exists_max_image (fun v => fδ v (tmax v)) hB_ne
  let t₀ : ℝ := tmax i₀
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := htmax_mem i₀
  have hglobal : ∀ i : V, ∀ t ∈ Set.Icc 0 T, fδ i t ≤ max (fδ i₀ t₀) 0 := by
    intro i t ht
    by_cases hmem : i ∈ B
    · exact le_trans (le_trans (htmax_le i t ht) (hi₀_max i hmem)) (le_max_left _ _)
    · have hgt : R < G.dist i v₀ := by
        by_contra hle; push_neg at hle; exact hmem ((hB i).mp hle)
      have hM_lt : M < δ * (G.dist i v₀ : ℝ) := by
        have h1 : M / δ ≤ (R : ℝ) := Nat.le_ceil _
        have h2 : (R : ℝ) < (G.dist i v₀ : ℝ) := by exact_mod_cast hgt
        have h3 : M / δ < (G.dist i v₀ : ℝ) := lt_of_le_of_lt h1 h2
        have h4 := (div_lt_iff₀ hδ).mp h3
        linarith
      have hneg : fδ i t ≤ 0 := by
        have hf_le : f i t ≤ M := (abs_le.mp (hM i t ht)).2
        have hCt : 0 ≤ C * δ * t := by have := ht.1; positivity
        dsimp only [fδ]; linarith
      exact le_trans hneg (le_max_right _ _)
  suffices hnp : fδ i₀ t₀ ≤ 0 by
    have h1 := hglobal i₁ t₁ ht₁
    rwa [max_eq_right hnp] at h1
  by_contra hpos
  push_neg at hpos
  have hall_le : ∀ i : V, ∀ t ∈ Set.Icc 0 T, fδ i t ≤ fδ i₀ t₀ := fun i t ht => by
    have := hglobal i t ht; rwa [max_eq_left hpos.le] at this
  by_cases ht₀0 : t₀ = 0
  · have hle : fδ i₀ t₀ ≤ f i₀ 0 := by
      dsimp only [fδ]; rw [ht₀0]; simp; positivity
    linarith [hf0 i₀]
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀0)
    have ht₀_ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, ht₀_mem.2⟩
    have hdδ : HasDerivAt (fδ i₀) (deriv (f i₀) t₀ - C * δ) t₀ := by
      have h1 := (hf_deriv i₀ t₀ ht₀_ioc).sub_const (δ * (G.dist i₀ v₀ : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => C * δ * t) (C * δ) t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul (C * δ)
      exact h1.sub h2
    have hslope_nn : 0 ≤ deriv (f i₀) t₀ - C * δ := by
      have htend := hdδ.tendsto_slope_zero_left
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (show -t₀ < 0 by linarith)] with s hs
      have hmem : t₀ + s ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, ht₀_mem.2]⟩
      have hdiff_np : fδ i₀ (t₀ + s) - fδ i₀ t₀ ≤ 0 := sub_nonpos.mpr (hall_le i₀ (t₀ + s) hmem)
      simpa [smul_eq_mul, div_eq_inv_mul] using div_nonneg_of_nonpos hdiff_np hs.2.le
    have hlap_np : graphLap G (fun a b => ω a b t₀) (fun v => fδ v t₀) i₀ ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hω_nn i₀ j t₀ ht₀_mem)
        (sub_nonpos.mpr (hall_le j t₀ ht₀_mem))
    have hlap_dist : graphLap G (fun a b => ω a b t₀) (fun v => (G.dist v v₀ : ℝ)) i₀ < C := by
      have hle : graphLap G (fun a b => ω a b t₀) (fun v => (G.dist v v₀ : ℝ)) i₀ ≤
          ∑ j ∈ G.neighborFinset i₀, ω i₀ j t₀ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hadj : G.Adj i₀ j := (G.mem_neighborFinset i₀ j).mp hj
        have hstep : G.dist j v₀ ≤ G.dist i₀ v₀ + 1 := by
          obtain ⟨q, hq⟩ := (hconn i₀ v₀).exists_walk_length_eq_dist
          calc G.dist j v₀ ≤ (SimpleGraph.Walk.cons hadj.symm q).length := SimpleGraph.dist_le _
            _ = G.dist i₀ v₀ + 1 := by simp [hq]
        have hsub : (G.dist j v₀ : ℝ) - (G.dist i₀ v₀ : ℝ) ≤ 1 := by
          have : (G.dist j v₀ : ℝ) ≤ (G.dist i₀ v₀ : ℝ) + 1 := by exact_mod_cast hstep
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hsub (hω_nn i₀ j t₀ ht₀_mem)) (by linarith)
      exact lt_of_le_of_lt hle (hω_bd i₀ t₀ ht₀_mem)
    have hlap_rel : graphLap G (fun a b => ω a b t₀) (fun v => f v t₀) i₀ =
        graphLap G (fun a b => ω a b t₀) (fun v => fδ v t₀) i₀ +
        δ * graphLap G (fun a b => ω a b t₀) (fun v => (G.dist v v₀ : ℝ)) i₀ := by
      dsimp only [graphLap, fδ]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hg_term : g i₀ t₀ * f i₀ t₀ ≤ 0 := by
      have hgle := hg_np i₀ t₀ ht₀_mem
      have hfle : fδ i₀ t₀ ≤ f i₀ t₀ := by
        have hnn : 0 ≤ δ * (G.dist i₀ v₀ : ℝ) + C * δ * t₀ := by have := ht₀_mem.1; positivity
        dsimp only [fδ]; linarith
      calc g i₀ t₀ * f i₀ t₀ ≤ g i₀ t₀ * fδ i₀ t₀ := mul_le_mul_of_nonpos_left hfle hgle
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hgle hpos.le
    have hbound := hode i₀ t₀ ht₀_ioc
    rw [hlap_rel] at hbound
    have hdist_lt : δ * graphLap G (fun a b => ω a b t₀) (fun v => (G.dist v v₀ : ℝ)) i₀ < C * δ := by
      nlinarith [hlap_dist, hδ]
    linarith

private lemma part4 {V : Type} [Nonempty V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (hconn : G.Connected) (T : ℝ) (ω : V → V → ℝ → ℝ) (C C₀ : ℝ)
    (f g : V → ℝ → ℝ)
    (hT : 0 < T)
    (hω_nn : ∀ i j t, t ∈ Set.Icc 0 T → 0 ≤ ω i j t)
    (hω_bd : ∀ i t, t ∈ Set.Icc 0 T → ∑ j ∈ G.neighborFinset i, ω i j t < C)
    (hg_bd : ∀ i t, t ∈ Set.Icc 0 T → g i t ≤ C₀)
    (hf_bd : ∃ M : ℝ, ∀ i t, t ∈ Set.Icc 0 T → |f i t| ≤ M)
    (hf_cont : ∀ i, ContinuousOn (f i) (Set.Icc 0 T))
    (hf_deriv : ∀ i t, t ∈ Set.Ioc 0 T → HasDerivAt (f i) (deriv (f i) t) t) :
    ((∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t ≤ graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
      (∀ i, f i 0 ≤ 0) →
      ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ 0) ∧
    ((∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t = graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
      (∀ i, f i 0 = 0) →
      ∀ i t, t ∈ Set.Icc 0 T → f i t = 0) ∧
    (∀ C₁ C₂ : ℝ, C₁ ≤ 0 → 0 ≤ C₂ →
      (∀ i t, t ∈ Set.Icc 0 T → g i t ≤ 0) →
      (∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t = graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
      (∀ i, C₁ ≤ f i 0 ∧ f i 0 ≤ C₂) →
      ∀ i t, t ∈ Set.Icc 0 T → C₁ ≤ f i t ∧ f i t ≤ C₂) := by
  have hmax : (∀ i t, t ∈ Set.Ioc 0 T →
      deriv (f i) t ≤ graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
      (∀ i, f i 0 ≤ 0) →
      ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ 0 := by
    intro hode hf0
    let f' : V → ℝ → ℝ := fun i t => Real.exp (-C₀ * t) * f i t
    let g' : V → ℝ → ℝ := fun i t => g i t - C₀
    obtain ⟨M, hM⟩ := hf_bd
    have hM' : ∃ M' : ℝ, ∀ i t, t ∈ Set.Icc 0 T → |f' i t| ≤ M' := by
      refine ⟨Real.exp (|C₀| * T) * max M 0, fun i t ht => ?_⟩
      dsimp only [f']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (le_trans (hM i t ht) (le_max_left _ _)) (abs_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by
        have h1 : -C₀ ≤ |C₀| := by linarith [neg_abs_le C₀]
        nlinarith [ht.1, ht.2, abs_nonneg C₀])
    have hf'_cont : ∀ i, ContinuousOn (f' i) (Set.Icc 0 T) := fun i =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hf_cont i)
    have hf'_deriv : ∀ i t, t ∈ Set.Ioc 0 T → HasDerivAt (f' i) (deriv (f' i) t) t := by
      intro i t ht
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-C₀ * x)) (Real.exp (-C₀ * t) * (-C₀)) t :=
        ((hasDerivAt_id t).const_mul (-C₀)).exp.congr_deriv (by dsimp [id]; ring)
      have hd : HasDerivAt (f' i) (Real.exp (-C₀ * t) * (-C₀) * f i t + Real.exp (-C₀ * t) * deriv (f i) t) t :=
        h1.mul (hf_deriv i t ht)
      exact hd.congr_deriv hd.deriv.symm
    have hode' : ∀ i t, t ∈ Set.Ioc 0 T →
        deriv (f' i) t ≤ graphLap G (fun a b => ω a b t) (fun v => f' v t) i + g' i t * f' i t := by
      intro i t ht
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-C₀ * x)) (Real.exp (-C₀ * t) * (-C₀)) t :=
        ((hasDerivAt_id t).const_mul (-C₀)).exp.congr_deriv (by dsimp [id]; ring)
      have hd : HasDerivAt (f' i) (Real.exp (-C₀ * t) * (-C₀) * f i t + Real.exp (-C₀ * t) * deriv (f i) t) t :=
        h1.mul (hf_deriv i t ht)
      rw [hd.deriv]
      have hlap : graphLap G (fun a b => ω a b t) (fun v => f' v t) i =
          Real.exp (-C₀ * t) * graphLap G (fun a b => ω a b t) (fun v => f v t) i := by
        dsimp only [graphLap, f']; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlap]
      dsimp only [g', f']
      nlinarith [hode i t ht, Real.exp_pos (-C₀ * t)]
    intro i t ht
    have hle := max_prin_zero G hconn T ω C f' g' hT hω_nn hω_bd
      (fun a s hs => sub_nonpos.mpr (hg_bd a s hs)) hM' hf'_cont hf'_deriv hode'
      (fun a => by dsimp only [f']; simp [hf0 a]) i t ht
    dsimp only [f'] at hle
    exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  refine ⟨hmax, ?_, ?_⟩
  · intro hode hf0 i t ht
    have hle := hmax (fun a s hs => (hode a s hs).le) (fun a => (hf0 a).le) i t ht
    let f' : V → ℝ → ℝ := fun a s => Real.exp (-C₀ * s) * (-f a s)
    let g' : V → ℝ → ℝ := fun a s => g a s - C₀
    have hM' : ∃ M' : ℝ, ∀ a s, s ∈ Set.Icc 0 T → |f' a s| ≤ M' := by
      obtain ⟨M, hM⟩ := hf_bd
      refine ⟨Real.exp (|C₀| * T) * max M 0, fun a s hs => ?_⟩
      dsimp only [f']
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      refine mul_le_mul ?_ (le_trans (hM a s hs) (le_max_left _ _)) (abs_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by
        have h1 : -C₀ ≤ |C₀| := by linarith [neg_abs_le C₀]
        nlinarith [hs.1, hs.2, abs_nonneg C₀])
    have hge_exp := max_prin_zero G hconn T ω C f' g' hT hω_nn hω_bd
      (fun a s hs => sub_nonpos.mpr (hg_bd a s hs)) hM'
      (fun a => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hf_cont a).neg)
      (fun a s hs => by
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-C₀ * x)) (Real.exp (-C₀ * s) * (-C₀)) s :=
          ((hasDerivAt_id s).const_mul (-C₀)).exp.congr_deriv (by dsimp [id]; ring)
        have hd : HasDerivAt (f' a) (Real.exp (-C₀ * s) * (-C₀) * (-f a s) + Real.exp (-C₀ * s) * (-deriv (f a) s)) s :=
          h1.mul (hf_deriv a s hs).neg
        exact hd.congr_deriv hd.deriv.symm)
      (fun a s hs => by
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-C₀ * x)) (Real.exp (-C₀ * s) * (-C₀)) s :=
          ((hasDerivAt_id s).const_mul (-C₀)).exp.congr_deriv (by dsimp [id]; ring)
        have hd : HasDerivAt (f' a) (Real.exp (-C₀ * s) * (-C₀) * (-f a s) + Real.exp (-C₀ * s) * (-deriv (f a) s)) s :=
          h1.mul (hf_deriv a s hs).neg
        rw [hd.deriv]
        have hlap : graphLap G (fun u v => ω u v s) (fun v => f' v s) a =
            -Real.exp (-C₀ * s) * graphLap G (fun u v => ω u v s) (fun v => f v s) a := by
          dsimp only [graphLap, f']; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlap]
        dsimp only [g', f']
        nlinarith [hode a s hs, Real.exp_pos (-C₀ * s)])
      (fun a => by dsimp only [f']; simp [hf0 a]) i t ht
    dsimp only [f'] at hge_exp
    have hneg : -f i t ≤ 0 := nonpos_of_mul_nonpos_right hge_exp (Real.exp_pos _)
    linarith
  · intro C₁ C₂ hC₁ hC₂ hg_np hode hinit i t ht
    have hup : f i t - C₂ ≤ 0 := max_prin_zero G hconn T ω C (fun a s => f a s - C₂) g hT
      hω_nn hω_bd hg_np
      (by obtain ⟨M, hM⟩ := hf_bd; exact ⟨M + C₂, fun a s hs => by
        linarith [abs_sub (f a s) C₂, hM a s hs, abs_of_nonneg hC₂]⟩)
      (fun a => (hf_cont a).sub continuousOn_const)
      (fun a s hs => by have := (hf_deriv a s hs).sub_const C₂; rw [this.deriv]; exact this)
      (fun a s hs => by
        have hd : deriv (fun x => f a x - C₂) s = deriv (f a) s :=
          ((hf_deriv a s hs).sub_const C₂).deriv
        have hl : graphLap G (fun u v => ω u v s) (fun v => f v s - C₂) a =
            graphLap G (fun u v => ω u v s) (fun v => f v s) a := by
          dsimp only [graphLap]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hd, hl, hode a s hs]
        nlinarith [hg_np a s ⟨hs.1.le, hs.2⟩, hC₂])
      (fun a => sub_nonpos.mpr (hinit a).2) i t ht
    have hdn : C₁ - f i t ≤ 0 := max_prin_zero G hconn T ω C (fun a s => C₁ - f a s) g hT
      hω_nn hω_bd hg_np
      (by obtain ⟨M, hM⟩ := hf_bd; exact ⟨M + (-C₁), fun a s hs => by
        have : |C₁ - f a s| ≤ |C₁| + |f a s| := abs_sub _ _
        rw [abs_of_nonpos hC₁] at this; linarith [hM a s hs]⟩)
      (fun a => continuousOn_const.sub (hf_cont a))
      (fun a s hs => by
        have hd : HasDerivAt (fun x => C₁ - f a x) (0 - deriv (f a) s) s :=
          (hasDerivAt_const s C₁).sub (hf_deriv a s hs)
        exact hd.congr_deriv hd.deriv.symm)
      (fun a s hs => by
        have hd : deriv (fun x => C₁ - f a x) s = -deriv (f a) s := by
          simpa using ((hasDerivAt_const s C₁).sub (hf_deriv a s hs)).deriv
        have hl : graphLap G (fun u v => ω u v s) (fun v => C₁ - f v s) a =
            -graphLap G (fun u v => ω u v s) (fun v => f v s) a := by
          dsimp only [graphLap]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hd, hl, hode a s hs]
        nlinarith [hg_np a s ⟨hs.1.le, hs.2⟩, hC₁])
      (fun a => sub_nonpos.mpr (hinit a).1) i t ht
    exact ⟨by linarith, by linarith⟩

/-! ### Part 5: Taylor estimate and uniform l2 energy decay -/

private lemma part5_taylor (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    (hdF0 : deriv F 0 = 0) :
    ∃ δ₀ C₀ : ℝ, 0 < δ₀ ∧ 0 < C₀ ∧
      ∀ x : ℝ, |x| ≤ δ₀ → |F x| ≤ C₀ * x ^ 2 ∧ |deriv F x| ≤ C₀ * |x| := by
  have hd1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hd1_c1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hd2 : Differentiable ℝ (deriv F) := hd1_c1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv F)) := hd1_c1.continuous_deriv le_rfl
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num, by norm_num⟩ :
    Set.Nonempty (Set.Icc (-1 : ℝ) 1)) (hc2.abs.continuousOn)
  let C₀ : ℝ := max 1 |deriv (deriv F) xm|
  refine ⟨1, C₀, one_pos, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx => ?_⟩
  have hd_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (deriv F) t‖ ≤ C₀ := fun t ht => by
    rw [Real.norm_eq_abs]; exact le_trans (hxm ht) (le_max_right _ _)
  have h1 : ∀ y : ℝ, |y| ≤ 1 → |deriv F y| ≤ C₀ * |y| := fun y hy => by
    have hmem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv F) (s := Set.Icc (-1) 1)
      (fun t _ => (hd2 t).hasDerivAt.hasDerivWithinAt)
      hd_bd (convex_Icc (-1) 1) (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num) hmem
    simpa [hdF0, Real.norm_eq_abs] using h
  have h2 : |F x| ≤ C₀ * x ^ 2 := by
    have hmem : x ∈ Set.Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
    have hbd_x : ∀ t ∈ Set.Icc (-|x|) |x|, ‖deriv F t‖ ≤ C₀ * |x| := fun t ht => by
      have habs_t : |t| ≤ |x| := abs_le.mpr ht
      rw [Real.norm_eq_abs]
      exact le_trans (h1 t (le_trans habs_t hx))
        (mul_le_mul_of_nonneg_left habs_t (le_trans zero_le_one (le_max_left _ _)))
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := Set.Icc (-|x|) |x|)
      (fun t _ => (hd1 t).hasDerivAt.hasDerivWithinAt)
      hbd_x (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ hmem
    simpa [hF0, Real.norm_eq_abs, sq, mul_assoc, sq_abs] using this
  exact ⟨h2, h1 x hx⟩

private lemma part5_energy {V : Type} [Infinite V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (hconn : G.Connected)
    (u : ℕ → V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hu_sum : ∀ n, Summable fun v : V => (u n v) ^ 2)
    (hu_bd : ∀ n, ∑' v : V, (u n v) ^ 2 ≤ M ^ 2)
    (he_sum : ∀ n, Summable fun e : G.edgeSet =>
      Sym2.lift ⟨fun i j => (u n i - u n j) ^ 2, fun i j => by ring⟩ e.val)
    (he_lim : Tendsto (fun n => edgeEnergy G (u n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ v : V, |u n v| ≤ ε := by
  classical
  intro ε hε
  let N : ℕ := Nat.ceil (4 * M ^ 2 / ε ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_big : M ^ 2 < (N : ℝ) * (ε / 2) ^ 2 := by
    have h1 : 4 * M ^ 2 / ε ^ 2 ≤ (Nat.ceil (4 * M ^ 2 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : 4 * M ^ 2 / ε ^ 2 < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    have h3 : 4 * M ^ 2 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h2
    linarith
  have hsmall : ∀ᶠ n in atTop, edgeEnergy G (u n) < ε ^ 2 / (4 * (N : ℝ)) := by
    exact he_lim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hsmall
  refine ⟨K, fun n hn v => ?_⟩
  by_contra hgt
  push_neg at hgt
  -- Find a vertex w at distance ≥ N from v using finiteness of the ball of radius N - 1
  obtain ⟨B, hB⟩ := finite_ball_clean G hconn v N
  have hex_w : ∃ w : V, N ≤ G.dist v w := by
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset B
    refine ⟨w, ?_⟩
    by_contra hlt; push_neg at hlt
    exact hw ((hB w).mp (by rw [SimpleGraph.dist_comm]; exact hlt.le))
  obtain ⟨w, hdw⟩ := hex_w
  obtain ⟨p, hp_len⟩ := (hconn v w).exists_walk_length_eq_dist
  let q : G.Walk v w := p.bypass
  have hq_path : q.IsPath := p.bypass_isPath
  have hq_len : N ≤ q.length := by
    have h1 : G.dist v w ≤ q.length := SimpleGraph.dist_le q
    omega
  have hsupp_len : N + 1 ≤ q.support.length := by
    rw [SimpleGraph.Walk.length_support]; omega
  let vs : Fin (N + 1) → V := fun k => q.support[k.val]'(lt_of_lt_of_le k.isLt hsupp_len)
  have hvs_inj : Function.Injective vs := by
    intro k₁ k₂ heq
    have hnodup : q.support.Nodup := hq_path.support_nodup
    have h := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨k₁.val, lt_of_lt_of_le k₁.isLt hsupp_len⟩)
      (a₂ := ⟨k₂.val, lt_of_lt_of_le k₂.isLt hsupp_len⟩) heq
    exact Fin.ext (Fin.mk.inj h)
  have hvs_zero : vs 0 = v := by
    dsimp only [vs]
    have hhead : q.support.head q.support_ne_nil = v := q.head_support
    simpa [List.head_eq_getElem_zero] using hhead
  have hvs_adj : ∀ k : Fin N, G.Adj (vs k.castSucc) (vs k.succ) := by
    intro k
    have hch := q.isChain_adj_support
    exact (List.isChain_iff_getElem.mp hch) k.val (by
      rw [SimpleGraph.Walk.length_support]; omega)
  let ef : Fin N → G.edgeSet := fun k =>
    ⟨s(vs k.castSucc, vs k.succ), (SimpleGraph.mem_edgeSet G).mpr (hvs_adj k)⟩
  have hef_inj : Function.Injective ef := by
    intro k₁ k₂ heq
    have h := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (hvs_inj h1); exact Fin.ext this
    · have a1 := congrArg Fin.val (hvs_inj h1)
      have a2 := congrArg Fin.val (hvs_inj h2)
      dsimp at a1 a2; omega
  have he_fin_le : ∑ k : Fin N, (u n (vs k.castSucc) - u n (vs k.succ)) ^ 2 ≤
      edgeEnergy G (u n) := by
    let gE : G.edgeSet → ℝ := fun e =>
      Sym2.lift ⟨fun i j => (u n i - u n j) ^ 2, fun i j => by ring⟩ e.val
    have hgE_nn : ∀ e : G.edgeSet, 0 ≤ gE e := fun e => by
      rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ a b => exact sq_nonneg _
    have hsum_eq : ∑ k : Fin N, (u n (vs k.castSucc) - u n (vs k.succ)) ^ 2 =
        ∑ e ∈ Finset.univ.image ef, gE e := by
      rw [Finset.sum_image (fun a _ b _ hab => hef_inj hab)]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hsum_eq]
    exact (he_sum n).sum_le_tsum (Finset.univ.image ef) (fun e _ => hgE_nn e)
  have hvertex_lb : ∀ k : Fin (N + 1), ε / 2 < |u n (vs k)| := by
    intro k
    have htel : u n (vs k) - u n v =
        ∑ j ∈ Finset.range k.val,
          (if hj : j < N then u n (vs ⟨j + 1, by omega⟩) - u n (vs ⟨j, by omega⟩) else 0) := by
      rw [show u n v = u n (vs 0) by rw [hvs_zero]]
      have h : ∀ m : ℕ, (hm : m < N + 1) →
          u n (vs ⟨m, hm⟩) - u n (vs 0) =
            ∑ j ∈ Finset.range m,
              (if hj : j < N then u n (vs ⟨j + 1, by omega⟩) - u n (vs ⟨j, by omega⟩) else 0) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (by omega), dif_pos (by omega)]
          ring
      exact h k.val k.isLt
    have hcs_sq : (u n (vs k) - u n v) ^ 2 ≤
        (k.val : ℝ) * ∑ j ∈ Finset.range k.val,
          (if hj : j < N then (u n (vs ⟨j, by omega⟩) - u n (vs ⟨j + 1, by omega⟩)) ^ 2 else 0) := by
      rw [htel]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k.val)
        (f := fun j => if hj : j < N then u n (vs ⟨j + 1, by omega⟩) - u n (vs ⟨j, by omega⟩) else 0)
      rw [Finset.card_range] at hcs
      refine le_trans hcs ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      split_ifs <;> ring_nf <;> rfl
    have hsum_le : ∑ j ∈ Finset.range k.val,
        (if hj : j < N then (u n (vs ⟨j, by omega⟩) - u n (vs ⟨j + 1, by omega⟩)) ^ 2 else 0) ≤
        ∑ j : Fin N, (u n (vs j.castSucc) - u n (vs j.succ)) ^ 2 := by
      have hsub : ∑ j ∈ Finset.range k.val,
          (if hj : j < N then (u n (vs ⟨j, by omega⟩) - u n (vs ⟨j + 1, by omega⟩)) ^ 2 else 0) ≤
          ∑ j ∈ Finset.range N,
          (if hj : j < N then (u n (vs ⟨j, by omega⟩) - u n (vs ⟨j + 1, by omega⟩)) ^ 2 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ => by split_ifs <;> positivity)
      refine le_trans hsub ?_
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun j _ => by rw [dif_pos j.isLt]; rfl
    have hdiff_sq : (u n (vs k) - u n v) ^ 2 < (ε / 2) ^ 2 := by
      have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
      have hE := hK n hn
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      calc (u n (vs k) - u n v) ^ 2
          ≤ (k.val : ℝ) * ∑ j : Fin N, (u n (vs j.castSucc) - u n (vs j.succ)) ^ 2 :=
            le_trans hcs_sq (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
        _ ≤ (N : ℝ) * edgeEnergy G (u n) :=
            mul_le_mul hk_le he_fin_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_r.le
        _ < (N : ℝ) * (ε ^ 2 / (4 * (N : ℝ))) := mul_lt_mul_of_pos_left hE hN_r
        _ = (ε / 2) ^ 2 := by field_simp [hN_r.ne']; ring
    have hdiff_abs : |u n (vs k) - u n v| < ε / 2 := by
      have := sq_lt_sq.mp hdiff_sq; rwa [abs_of_pos (half_pos hε)] at this
    have htri : |u n v| ≤ |u n (vs k)| + |u n (vs k) - u n v| := by
      have := abs_add_le (u n (vs k)) (u n v - u n (vs k))
      rw [show u n (vs k) + (u n v - u n (vs k)) = u n v by ring,
        abs_sub_comm (u n v) (u n (vs k))] at this
      exact this
    linarith
  have hsum_big : (N : ℝ) * (ε / 2) ^ 2 ≤ M ^ 2 := by
    have h1 : ∑ k : Fin (N + 1), (u n (vs k)) ^ 2 =
        ∑ x ∈ Finset.univ.image vs, (u n x) ^ 2 :=
      (Finset.sum_image (s := Finset.univ) (g := vs) (f := fun x => (u n x) ^ 2)
        (fun a _ b _ hab => hvs_inj hab)).symm
    have h2 : ∑ x ∈ Finset.univ.image vs, (u n x) ^ 2 ≤ ∑' x : V, (u n x) ^ 2 :=
      (hu_sum n).sum_le_tsum (Finset.univ.image vs) (fun x _ => sq_nonneg _)
    have h3 : ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2 ≤ ∑ k : Fin (N + 1), (u n (vs k)) ^ 2 := by
      calc ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2
          = ∑ _ : Fin (N + 1), (ε / 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin (N + 1), (u n (vs k)) ^ 2 :=
            Finset.sum_le_sum fun k _ => by
              have hk := hvertex_lb k
              nlinarith [sq_abs (u n (vs k)), half_pos hε]
    have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    nlinarith [h1, h2, h3, hu_bd n, hN1]
  linarith

end OMA_P_2506_05036_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_05036_c2.main :=
  ⟨OMA_P_2506_05036_c2.part1,
   OMA_P_2506_05036_c2.part2,
   OMA_P_2506_05036_c2.part3,
   OMA_P_2506_05036_c2.part4,
   ⟨OMA_P_2506_05036_c2.part5_taylor,
    OMA_P_2506_05036_c2.part5_energy⟩⟩
