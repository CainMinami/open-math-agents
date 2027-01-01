import OMAStatements.S_mo_301063_c2

namespace OMA301063

open OMA.S_mo_301063_c2
open scoped BigOperators ComplexOrder

section CompactHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma inner_self_re (x : E) : (@inner ℂ E _ x x).re = ‖x‖ ^ 2 := by
  simpa using (@inner_self_eq_norm_sq ℂ E _ _ _ x)

private lemma inner_self_eq_sq (x : E) : @inner ℂ E _ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.ofReal_pow] using (@inner_self_eq_norm_sq_to_K ℂ E _ _ _ x)

private lemma re_inner_symm_sa {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (x y : E) :
    (@inner ℂ E _ y (T x)).re = (@inner ℂ E _ x (T y)).re := by
  have h1 : @inner ℂ E _ y (T x) = @inner ℂ E _ (T y) x := by
    rw [← ContinuousLinearMap.adjoint_inner_right, show ContinuousLinearMap.adjoint T = T from hT]
  rw [h1, ← inner_conj_symm (T y) x, Complex.conj_re]

private lemma symPart_isSelfAdjoint (A : E →L[ℂ] E) : IsSelfAdjoint (symPart A) := by
  change ContinuousLinearMap.adjoint (symPart A) = symPart A
  simp only [symPart, map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [hhalf, add_comm]

private lemma re_inner_symPart (A : E →L[ℂ] E) (x : E) :
    (@inner ℂ E _ x (symPart A x)).re = (@inner ℂ E _ x (A x)).re := by
  simp only [symPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hconj : (@inner ℂ E _ (A x) x).re = (@inner ℂ E _ x (A x)).re := by
    rw [← inner_conj_symm (A x) x, Complex.conj_re]
  have hre : ((1 / 2 : ℂ) * (@inner ℂ E _ x (A x) + @inner ℂ E _ (A x) x)).re =
      (1 / 2 : ℝ) * ((@inner ℂ E _ x (A x)).re + (@inner ℂ E _ (A x) x).re) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  rw [hre, hconj]; ring

private lemma isCompactOperator_adjoint {A : E →L[ℂ] E} (hA : IsCompactOperator (A : E → E)) :
    IsCompactOperator (ContinuousLinearMap.adjoint A : E → E) := by
  change IsCompactOperator ((ContinuousLinearMap.adjoint A).toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ : ℝ := ε / 5 with hδ_def
  have hδ : 0 < δ := by positivity
  have hAtb : TotallyBounded (A '' Metric.closedBall (0 : E) 1) :=
    (hA.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨tA, htA_fin, htA_cov⟩ := Metric.totallyBounded_iff.mp hAtb δ hδ
  classical
  let F := htA_fin.toFinset
  let Φ : E →L[ℂ] (F → ℂ) := ContinuousLinearMap.pi fun y : F => innerSL ℂ y.1
  have hΦ_bdd : Bornology.IsBounded (Φ '' Metric.closedBall (0 : E) 1) :=
    Φ.lipschitz.isBounded_image Metric.isBounded_closedBall
  have hΦ_tb : TotallyBounded (Φ '' Metric.closedBall (0 : E) 1) := by
    obtain ⟨r, hr⟩ := hΦ_bdd.subset_closedBall 0
    exact (isCompact_closedBall (0 : F → ℂ) r).totallyBounded.subset hr
  obtain ⟨tΦ, htΦ_fin, htΦ_cov⟩ := Metric.totallyBounded_iff.mp hΦ_tb δ hδ
  let SΦ := htΦ_fin.toFinset.filter fun z => (Metric.ball z δ ∩ Φ '' Metric.closedBall (0 : E) 1).Nonempty
  have hrep_ex : ∀ z ∈ SΦ, ∃ x ∈ Metric.closedBall (0 : E) 1, Φ x ∈ Metric.ball z δ := by
    intro z hz
    obtain ⟨w, hw_b, x, hx_cb, rfl⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨x, hx_cb, hw_b⟩
  choose g hg_cb hg_ball using hrep_ex
  let t : Set E := Set.image (fun z : SΦ => ContinuousLinearMap.adjoint A (g z.1 z.2)) Set.univ
  refine ⟨t, Set.toFinite t, ?_⟩
  rintro _ ⟨x, hx_cb, rfl⟩
  have hΦx : Φ x ∈ ⋃ z ∈ tΦ, Metric.ball z δ := htΦ_cov ⟨x, hx_cb, rfl⟩
  obtain ⟨z, hz_tΦ, hz_ball⟩ := Set.mem_iUnion₂.mp hΦx
  have hz_SΦ : z ∈ SΦ := Finset.mem_filter.mpr
    ⟨htΦ_fin.mem_toFinset.mpr hz_tΦ, ⟨Φ x, hz_ball, ⟨x, hx_cb, rfl⟩⟩⟩
  refine Set.mem_iUnion₂.mpr ⟨ContinuousLinearMap.adjoint A (g z hz_SΦ), ⟨⟨z, hz_SΦ⟩, Set.mem_univ _, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖ContinuousLinearMap.adjoint A x - ContinuousLinearMap.adjoint A (g z hz_SΦ)‖ < ε
  rw [← map_sub]
  have hnorm_diff : ‖x - g z hz_SΦ‖ ≤ 2 := by
    calc ‖x - g z hz_SΦ‖ ≤ ‖x‖ + ‖g z hz_SΦ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (by simpa [Metric.mem_closedBall] using hx_cb)
          (by simpa [Metric.mem_closedBall] using hg_cb z hz_SΦ)
      _ = 2 := by norm_num
  have hΦ_diff : ∀ y : F, ‖@inner ℂ E _ y.1 (x - g z hz_SΦ)‖ ≤ 2 * δ := by
    intro y
    have hdist : dist (Φ x) (Φ (g z hz_SΦ)) < 2 * δ := by
      calc dist (Φ x) (Φ (g z hz_SΦ)) ≤ dist (Φ x) z + dist z (Φ (g z hz_SΦ)) := dist_triangle _ _ _
        _ = dist (Φ x) z + dist (Φ (g z hz_SΦ)) z := by rw [dist_comm z]
        _ < δ + δ := add_lt_add (Metric.mem_ball.mp hz_ball) (Metric.mem_ball.mp (hg_ball z hz_SΦ))
        _ = 2 * δ := by ring
    have hle : ‖(Φ x - Φ (g z hz_SΦ)) y‖ ≤ ‖Φ x - Φ (g z hz_SΦ)‖ := norm_le_pi_norm _ y
    have hmap : (Φ x - Φ (g z hz_SΦ)) y = @inner ℂ E _ y.1 (x - g z hz_SΦ) := by
      simp [Φ, inner_sub_right]
    rw [← hmap]
    exact hle.trans (by rw [← dist_eq_norm]; exact hdist.le)
  have hle_op : ‖ContinuousLinearMap.adjoint A (x - g z hz_SΦ)‖ ≤ 4 * δ := by
    set w := ContinuousLinearMap.adjoint A (x - g z hz_SΦ)
    by_cases hw : w = 0
    · rw [hw, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let v : E := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hw_pos.ne']
      have hAv : A v ∈ ⋃ y ∈ tA, Metric.ball y δ :=
        htA_cov ⟨v, by simp [Metric.mem_closedBall, hv_norm], rfl⟩
      obtain ⟨y, hy_tA, hy_ball⟩ := Set.mem_iUnion₂.mp hAv
      have hy_F : y ∈ F := htA_fin.mem_toFinset.mpr hy_tA
      have hinner_eq : @inner ℂ E _ w v = ((‖w‖ : ℝ) : ℂ) := by
        rw [show v = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, inner_smul_right, inner_self_eq_sq]
        have hwn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
        push_cast; field_simp [hwn]
      calc ‖w‖ = ‖((‖w‖ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        _ = ‖@inner ℂ E _ w v‖ := by rw [hinner_eq]
        _ = ‖@inner ℂ E _ (x - g z hz_SΦ) (A v)‖ := by
              rw [show w = ContinuousLinearMap.adjoint A (x - g z hz_SΦ) from rfl,
                ContinuousLinearMap.adjoint_inner_left]
        _ = ‖@inner ℂ E _ (A v) (x - g z hz_SΦ)‖ := by
              rw [← inner_conj_symm (A v), Complex.norm_conj]
        _ = ‖@inner ℂ E _ (A v - y) (x - g z hz_SΦ) + @inner ℂ E _ y (x - g z hz_SΦ)‖ := by
              rw [← inner_add_left, sub_add_cancel]
        _ ≤ ‖@inner ℂ E _ (A v - y) (x - g z hz_SΦ)‖ + ‖@inner ℂ E _ y (x - g z hz_SΦ)‖ :=
              norm_add_le _ _
        _ ≤ ‖A v - y‖ * ‖x - g z hz_SΦ‖ + 2 * δ :=
              add_le_add (norm_inner_le_norm _ _) (hΦ_diff ⟨y, hy_F⟩)
        _ ≤ δ * 2 + 2 * δ :=
              add_le_add (mul_le_mul (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy_ball).le)
                hnorm_diff (norm_nonneg _) hδ.le) le_rfl
        _ = 4 * δ := by ring
  linarith [hδ_def, hle_op]

private lemma isCompactOperator_symPart {A : E →L[ℂ] E} (hA : IsCompactOperator (A : E → E)) :
    IsCompactOperator (symPart A : E → E) := by
  have h1 : IsCompactOperator ((A + ContinuousLinearMap.adjoint A : E →L[ℂ] E) : E → E) :=
    hA.add (isCompactOperator_adjoint hA)
  exact h1.smul (1 / 2 : ℂ)

private lemma psd_cauchy_norm_sq {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hpsd : ∀ x : E, 0 ≤ (@inner ℂ E _ x (T x)).re) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖T‖ * (@inner ℂ E _ x (T x)).re := by
  have hcs : ∀ y : E, (@inner ℂ E _ x (T y)).re ^ 2 ≤
      (@inner ℂ E _ x (T x)).re * (@inner ℂ E _ y (T y)).re := by
    intro y
    set a := (@inner ℂ E _ y (T y)).re
    set b := (@inner ℂ E _ x (T y)).re
    set c := (@inner ℂ E _ x (T x)).re
    have hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
      intro t
      have ht := hpsd (x + (t : ℂ) • y)
      have hsym : (@inner ℂ E _ y (T x)).re = b := re_inner_symm_sa hT x y
      have hexp : (@inner ℂ E _ (x + (t : ℂ) • y) (T (x + (t : ℂ) • y))).re =
          a * t ^ 2 + 2 * b * t + c := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [hsym]; ring
      linarith
    have ha_nn : 0 ≤ a := hpsd y
    have hc_nn : 0 ≤ c := hpsd x
    by_cases ha : a = 0
    · have hb : b = 0 := by
        by_contra hbne
        have := hq (-(c + 1) / (2 * b))
        rw [ha, zero_mul, zero_add] at this
        have hsimp : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hbne]
        linarith
      simp [hb, ha]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
      have := hq (-b / a)
      have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
        field_simp [ha_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
  have h1 := hcs (T x)
  have hlhs : (@inner ℂ E _ x (T (T x))).re = ‖T x‖ ^ 2 := by
    have : @inner ℂ E _ x (T (T x)) = @inner ℂ E _ (T x) (T x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show ContinuousLinearMap.adjoint T = T from hT]
    rw [this, inner_self_re]
  have hrhs : (@inner ℂ E _ (T x) (T (T x))).re ≤ ‖T‖ * ‖T x‖ ^ 2 := by
    calc (@inner ℂ E _ (T x) (T (T x))).re
        ≤ ‖@inner ℂ E _ (T x) (T (T x))‖ := Complex.re_le_norm _
      _ ≤ ‖T x‖ * ‖T (T x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖T x‖ * (‖T‖ * ‖T x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖T x‖ ^ 2 := by ring
  rw [hlhs] at h1
  by_cases h0 : ‖T x‖ ^ 2 = 0
  · rw [h0]; exact mul_nonneg (norm_nonneg T) (hpsd x)
  · have hpos : 0 < ‖T x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    have hmul : ‖T x‖ ^ 2 * ‖T x‖ ^ 2 ≤ ((@inner ℂ E _ x (T x)).re * ‖T‖) * ‖T x‖ ^ 2 := by
      calc ‖T x‖ ^ 2 * ‖T x‖ ^ 2 = (‖T x‖ ^ 2) ^ 2 := by ring
        _ ≤ (@inner ℂ E _ x (T x)).re * (@inner ℂ E _ (T x) (T (T x))).re := h1
        _ ≤ (@inner ℂ E _ x (T x)).re * (‖T‖ * ‖T x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hrhs (hpsd x)
        _ = ((@inner ℂ E _ x (T x)).re * ‖T‖) * ‖T x‖ ^ 2 := by ring
    nlinarith

private lemma exists_top_eigenvector {H : E →L[ℂ] E} (hHc : IsCompactOperator (H : E → E))
    (hHs : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c)
    (hex : ∃ x : E, c * ‖x‖ ^ 2 < (@inner ℂ E _ x (H x)).re) :
    ∃ (u : E) (μ : ℝ), ‖u‖ = 1 ∧ c < μ ∧ H u = (μ : ℂ) • u ∧
      ∀ x : E, (@inner ℂ E _ x (H x)).re ≤ μ * ‖x‖ ^ 2 := by
  let R : Set ℝ := {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = (@inner ℂ E _ x (H x)).re}
  have hR_ne : R.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    have hx_ne : x ≠ 0 := fun h => by simp [h] at hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨_, ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by simp [norm_smul, hxp.ne'], rfl⟩⟩
  have hR_bdd : BddAbove R := by
    refine ⟨‖H‖, ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    calc (@inner ℂ E _ x (H x)).re ≤ ‖@inner ℂ E _ x (H x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖H x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖H‖ * ‖x‖) := mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _)
      _ = ‖H‖ := by rw [hx1]; ring
  set S : ℝ := sSup R
  have hbound : ∀ x : E, (@inner ℂ E _ x (H x)).re ≤ S * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy1 : ‖y‖ = 1 := by simp [y, norm_smul, hxp.ne']
      have hle : (@inner ℂ E _ y (H y)).re ≤ S := le_csSup hR_bdd ⟨y, hy1, rfl⟩
      have hscale : (@inner ℂ E _ y (H y)).re = (@inner ℂ E _ x (H x)).re / ‖x‖ ^ 2 := by
        simp only [y, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hxp.ne']
      rw [hscale, div_le_iff₀ (sq_pos_of_pos hxp)] at hle
      exact hle
  have hc_lt_S : c < S := by
    obtain ⟨x, hx⟩ := hex
    have hx_ne : x ≠ 0 := fun h => by simp [h] at hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    nlinarith [hbound x, sq_pos_of_pos hxp]
  have hS_pos : 0 < S := lt_trans hc hc_lt_S
  let T : E →L[ℂ] E := (S : ℂ) • ContinuousLinearMap.id ℂ E - H
  have hTs : IsSelfAdjoint T := by
    change ContinuousLinearMap.adjoint T = T
    simp only [T, map_sub, map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_id, show ContinuousLinearMap.adjoint H = H from hHs]
  have hTpsd : ∀ x : E, 0 ≤ (@inner ℂ E _ x (T x)).re := by
    intro x
    have := hbound x
    simp only [T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_self_re]
    linarith
  have hseq_ex : ∀ n : ℕ, ∃ x : E, ‖x‖ = 1 ∧ S - 1 / ((n : ℝ) + 1) < (@inner ℂ E _ x (H x)).re := by
    intro n
    have hlt : S - 1 / ((n : ℝ) + 1) < S := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨x, hx1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hR_ne hlt
    exact ⟨x, hx1, hr⟩
  choose x hx1 hx_gt using hseq_ex
  have hK : IsCompact (closure (H '' Metric.closedBall (0 : E) 1)) :=
    hHc.isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, H (x n) ∈ closure (H '' Metric.closedBall (0 : E) 1) := fun n =>
    subset_closure ⟨x n, by simp [Metric.mem_closedBall, hx1 n], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmem
  have hTlim : Filter.Tendsto (fun n => ‖T (x (φ n))‖) Filter.atTop (nhds 0) := by
    have hsq_le : ∀ n : ℕ, ‖T (x (φ n))‖ ^ 2 ≤ ‖T‖ / ((φ n : ℝ) + 1) := by
      intro n
      have h1 := psd_cauchy_norm_sq hTs hTpsd (x (φ n))
      have h2 : (@inner ℂ E _ (x (φ n)) (T (x (φ n)))).re < 1 / ((φ n : ℝ) + 1) := by
        have hg := hx_gt (φ n)
        simp only [T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          inner_self_re, hx1 (φ n)]
        linarith
      calc ‖T (x (φ n))‖ ^ 2 ≤ ‖T‖ * (@inner ℂ E _ (x (φ n)) (T (x (φ n)))).re := h1
        _ ≤ ‖T‖ * (1 / ((φ n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2.le (norm_nonneg T)
        _ = ‖T‖ / ((φ n : ℝ) + 1) := by ring
    have hdiv0 : Filter.Tendsto (fun n : ℕ => ‖T‖ / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hinf : Filter.Tendsto (fun n : ℕ => (φ n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop hinf
    have hsq0 : Filter.Tendsto (fun n => ‖T (x (φ n))‖ ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_le hdiv0
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hTvec0 : Filter.Tendsto (fun n => T (x (φ n))) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hTlim
  let u : E := ((S⁻¹ : ℝ) : ℂ) • y
  have hinvS : ((S⁻¹ : ℝ) : ℂ) * (S : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hS_pos.ne'
  have hSinv : (S : ℂ) * ((S⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hS_pos.ne'
  have hxlim : Filter.Tendsto (fun n => x (φ n)) Filter.atTop (nhds u) := by
    have hsum : Filter.Tendsto (fun n => T (x (φ n)) + H (x (φ n))) Filter.atTop (nhds (0 + y)) :=
      hTvec0.add hφ_lim
    simp only [zero_add, T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, sub_add_cancel] at hsum
    have hsm := hsum.const_smul ((S⁻¹ : ℝ) : ℂ)
    exact hsm.congr fun n => by rw [smul_smul, hinvS, one_smul]
  have hu_norm : ‖u‖ = 1 := by
    have hnl : Filter.Tendsto (fun n => ‖x (φ n)‖) Filter.atTop (nhds ‖u‖) := hxlim.norm
    have hconst : (fun n : ℕ => ‖x (φ n)‖) = fun _ => (1 : ℝ) := funext fun n => hx1 (φ n)
    rw [hconst] at hnl
    exact tendsto_nhds_unique hnl tendsto_const_nhds
  have hHu : H u = (S : ℂ) • u := by
    have h1 : Filter.Tendsto (fun n => H (x (φ n))) Filter.atTop (nhds (H u)) :=
      (H.continuous.tendsto u).comp hxlim
    have hHeq : H u = y := tendsto_nhds_unique h1 hφ_lim
    rw [hHeq]; change y = (S : ℂ) • (((S⁻¹ : ℝ) : ℂ) • y)
    rw [smul_smul, hSinv, one_smul]
  exact ⟨u, S, hu_norm, hc_lt_S, hHu, hbound⟩

private lemma isCompactOperator_restrict_closed {H : E →L[ℂ] E}
    (hHc : IsCompactOperator (H : E → E)) (W : Submodule ℂ E) (hW_closed : IsClosed (W : Set E))
    (hW_inv : ∀ x ∈ W, H x ∈ W) :
    let HW : W →L[ℂ] W := LinearMap.mkContinuous (H.toLinearMap.restrict hW_inv) ‖H‖
      (fun x => H.le_opNorm x.1)
    IsCompactOperator (HW : W → W) := by
  intro HW
  change IsCompactOperator HW.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  have hK : IsCompact (closure (H '' Metric.closedBall (0 : E) 1)) :=
    hHc.isCompact_closure_image_closedBall 1
  have hpre : IsCompact ((Subtype.val : W → E) ⁻¹' closure (H '' Metric.closedBall (0 : E) 1)) :=
    hW_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine hpre.of_isClosed_subset isClosed_closure ?_
  have hcl : IsClosed ((Subtype.val : W → E) ⁻¹' closure (H '' Metric.closedBall (0 : E) 1)) :=
    isClosed_closure.preimage continuous_subtype_val
  refine closure_minimal ?_ hcl
  rintro _ ⟨x, hx, rfl⟩
  exact subset_closure ⟨x.1, by simpa [Metric.mem_closedBall] using hx, rfl⟩

private structure GreedyBasis (H : E →L[ℂ] E) (c : ℝ) (r : ℕ) where
  u : Fin r → E
  μ : Fin r → ℝ
  horth : Orthonormal ℂ u
  hanti : Antitone μ
  hgt : ∀ j, c < μ j
  heig : ∀ j, H (u j) = (μ j : ℂ) • u j
  hrem : ∀ (j : Fin r) (x : E), (∀ i : Fin r, @inner ℂ E _ (u i) x = 0) →
    (@inner ℂ E _ x (H x)).re ≤ μ j * ‖x‖ ^ 2

private lemma greedy_extend {H : E →L[ℂ] E} (hHc : IsCompactOperator (H : E → E))
    (hHs : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) {r : ℕ} (g : GreedyBasis H c r)
    (hnot : ¬ ∀ x : E, (∀ j : Fin r, @inner ℂ E _ (g.u j) x = 0) →
      (@inner ℂ E _ x (H x)).re ≤ c * ‖x‖ ^ 2) :
    ∃ g' : GreedyBasis H c (r + 1),
      (∀ i : Fin r, g'.u (Fin.castSucc i) = g.u i) ∧
      (∀ i : Fin r, g'.μ (Fin.castSucc i) = g.μ i) := by
  push_neg at hnot
  obtain ⟨x₀, hx₀_orth, hx₀_gt⟩ := hnot
  let K : Submodule ℂ E := Submodule.span ℂ (Set.range g.u)
  let W : Submodule ℂ E := Kᗮ
  have hW_mem : ∀ x : E, x ∈ W ↔ ∀ j : Fin r, @inner ℂ E _ (g.u j) x = 0 := by
    intro x; rw [Submodule.mem_orthogonal]
    constructor
    · intro h j; exact h (g.u j) (Submodule.subset_span ⟨j, rfl⟩)
    · intro h w hw
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun y z _ _ hy hz => by rw [inner_add_left, hy, hz, add_zero])
        (fun a y _ hy => by rw [inner_smul_left, hy, mul_zero]) hw
      obtain ⟨j, rfl⟩ := hy; exact h j
  have hW_inv : ∀ x ∈ W, H x ∈ W := by
    intro x hx
    rw [hW_mem] at hx ⊢
    intro j
    rw [← ContinuousLinearMap.adjoint_inner_left, show ContinuousLinearMap.adjoint H = H from hHs,
      g.heig j, inner_smul_left, hx j, mul_zero]
  have hW_closed : IsClosed (W : Set E) := Submodule.isClosed_orthogonal K
  haveI : CompleteSpace W := hW_closed.completeSpace_coe
  let HW : W →L[ℂ] W := LinearMap.mkContinuous (H.toLinearMap.restrict hW_inv) ‖H‖
    (fun x => H.le_opNorm x.1)
  have hHW_c : IsCompactOperator (HW : W → W) :=
    isCompactOperator_restrict_closed hHc W hW_closed hW_inv
  have hHW_s : IsSelfAdjoint HW := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro a b
    change @inner ℂ E _ (H a.1) b.1 = @inner ℂ E _ a.1 (H b.1)
    rw [← ContinuousLinearMap.adjoint_inner_right, show ContinuousLinearMap.adjoint H = H from hHs]
  have hexW : ∃ w : W, c * ‖w‖ ^ 2 < (@inner ℂ W _ w (HW w)).re :=
    ⟨⟨x₀, (hW_mem x₀).mpr hx₀_orth⟩, hx₀_gt⟩
  obtain ⟨w, ν, hw1, hcν, hHWw, hmaxW⟩ := exists_top_eigenvector hHW_c hHW_s hc hexW
  have hw_orth : ∀ j : Fin r, @inner ℂ E _ (g.u j) w.1 = 0 := (hW_mem w.1).mp w.2
  have hw_eig : H w.1 = (ν : ℂ) • w.1 := congrArg Subtype.val hHWw
  have hν_val : (@inner ℂ E _ w.1 (H w.1)).re = ν := by
    rw [hw_eig, inner_smul_right, inner_self_eq_sq, show ‖w.1‖ = 1 from hw1]
    simp
  have hν_le : ∀ j : Fin r, ν ≤ g.μ j := by
    intro j
    have := g.hrem j w.1 hw_orth
    rw [hν_val, show ‖w.1‖ = 1 from hw1] at this
    linarith
  let u' : Fin (r + 1) → E := Fin.snoc g.u w.1
  let μ' : Fin (r + 1) → ℝ := Fin.snoc g.μ ν
  have horth' : Orthonormal ℂ u' := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [u', inner_self_eq_sq, show ‖w.1‖ = 1 from hw1]
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ite_false]
        rw [← inner_conj_symm, hw_orth j', map_zero]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [u', Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne, ite_false]
        exact hw_orth i'
      · simp only [u', Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp g.horth i' j'
  have hanti' : Antitone μ' := by
    intro i j hij
    refine Fin.lastCases (fun hij' => ?_) (fun i' hij' => ?_) i hij
    · have hj : j = Fin.last r := le_antisymm (Fin.le_last j) hij'
      rw [hj]
    · refine Fin.lastCases (fun _ => ?_) (fun j' hij'' => ?_) j hij'
      · simp only [μ', Fin.snoc_castSucc, Fin.snoc_last]; exact hν_le i'
      · simp only [μ', Fin.snoc_castSucc]
        exact g.hanti (Fin.castSucc_le_castSucc_iff.mp hij'')
  have hgt' : ∀ j : Fin (r + 1), c < μ' j := fun j =>
    Fin.lastCases (by simpa [μ'] using hcν) (fun j' => by simpa [μ'] using g.hgt j') j
  have heig' : ∀ j : Fin (r + 1), H (u' j) = (μ' j : ℂ) • u' j := fun j =>
    Fin.lastCases (by simpa [u', μ'] using hw_eig) (fun j' => by simpa [u', μ'] using g.heig j') j
  have hrem' : ∀ (j : Fin (r + 1)) (x : E), (∀ i : Fin (r + 1), @inner ℂ E _ (u' i) x = 0) →
      (@inner ℂ E _ x (H x)).re ≤ μ' j * ‖x‖ ^ 2 := by
    intro j x hx
    have hx_orth : ∀ i : Fin r, @inner ℂ E _ (g.u i) x = 0 := fun i => by
      simpa [u'] using hx (Fin.castSucc i)
    have hleν : (@inner ℂ E _ x (H x)).re ≤ ν * ‖x‖ ^ 2 :=
      hmaxW ⟨x, (hW_mem x).mpr hx_orth⟩
    refine Fin.lastCases (by simpa [μ'] using hleν) (fun j' => ?_) j
    simp only [μ', Fin.snoc_castSucc]
    exact hleν.trans (mul_le_mul_of_nonneg_right (hν_le j') (sq_nonneg _))
  exact ⟨⟨u', μ', horth', hanti', hgt', heig', hrem'⟩,
    fun i => by simp [u'], fun i => by simp [μ']⟩

private lemma exists_threshold_basis {H : E →L[ℂ] E} (hHc : IsCompactOperator (H : E → E))
    (hHs : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) :
    ∃ (r : ℕ) (u : Fin r → E) (μ : Fin r → ℝ),
      Orthonormal ℂ u ∧ Antitone μ ∧ (∀ j, c < μ j) ∧
      (∀ j, H (u j) = (μ j : ℂ) • u j) ∧
      (∀ x : E, (∀ j, @inner ℂ E _ (u j) x = 0) → (@inner ℂ E _ x (H x)).re ≤ c * ‖x‖ ^ 2) := by
  by_contra hno
  push_neg at hno
  have hfail : ∀ (r : ℕ) (g : GreedyBasis H c r),
      ∃ g' : GreedyBasis H c (r + 1),
        (∀ i : Fin r, g'.u (Fin.castSucc i) = g.u i) ∧
        (∀ i : Fin r, g'.μ (Fin.castSucc i) = g.μ i) := by
    intro r g
    refine greedy_extend hHc hHs hc g ?_
    intro hdone
    obtain ⟨x, hx_orth, hx_gt⟩ := hno r g.u g.μ g.horth g.hanti g.hgt g.heig
    linarith [hdone x hx_orth]
  choose ext hext_u hext_μ using hfail
  let g0 : GreedyBasis H c 0 :=
    ⟨Fin.elim0, Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0,
     fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let G : ∀ r : ℕ, GreedyBasis H c r := fun r => Nat.rec g0 (fun k gk => ext k gk) r
  have hG_step : ∀ (r : ℕ) (i : Fin r), (G (r + 1)).u (Fin.castSucc i) = (G r).u i :=
    fun r i => hext_u r (G r) i
  have hG_eq : ∀ (k n : ℕ) (hn : n < k), (G k).u ⟨n, hn⟩ = (G (n + 1)).u (Fin.last n) := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ m ih =>
      intro n hn
      by_cases hnm : n = m
      · subst hnm; rfl
      · have hlt : n < m := by omega
        calc (G (m + 1)).u ⟨n, hn⟩
            = (G (m + 1)).u (Fin.castSucc ⟨n, hlt⟩) := rfl
          _ = (G m).u ⟨n, hlt⟩ := hG_step m ⟨n, hlt⟩
          _ = (G (n + 1)).u (Fin.last n) := ih n hlt
  let seq : ℕ → E := fun n => (G (n + 1)).u (Fin.last n)
  let vals : ℕ → ℝ := fun n => (G (n + 1)).μ (Fin.last n)
  have hseq_norm : ∀ n, ‖seq n‖ = 1 := fun n => (G (n + 1)).horth.1 (Fin.last n)
  have hvals_gt : ∀ n, c < vals n := fun n => (G (n + 1)).hgt (Fin.last n)
  have hseq_eig : ∀ n, H (seq n) = (vals n : ℂ) • seq n := fun n => (G (n + 1)).heig (Fin.last n)
  have hseq_orth : ∀ m n, m < n → @inner ℂ E _ (seq m) (seq n) = 0 := by
    intro m n hmn
    have hm : seq m = (G (n + 1)).u ⟨m, by omega⟩ := (hG_eq (n + 1) m (by omega)).symm
    have hn : seq n = (G (n + 1)).u (Fin.last n) := rfl
    rw [hm, hn]
    have hne : (⟨m, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact (G (n + 1)).horth.2 hne
  have hdist_sq : ∀ m n, m < n → 2 * c ^ 2 ≤ ‖H (seq m) - H (seq n)‖ ^ 2 := by
    intro m n hmn
    have horthH : @inner ℂ E _ (H (seq m)) (H (seq n)) = 0 := by
      rw [hseq_eig m, hseq_eig n, inner_smul_left, inner_smul_right, hseq_orth m n hmn]
      simp
    have hpyth : ‖H (seq m) - H (seq n)‖ ^ 2 = ‖H (seq m)‖ ^ 2 + ‖H (seq n)‖ ^ 2 := by
      have h1 : ((‖H (seq m) - H (seq n)‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ E _ (H (seq m) - H (seq n)) (H (seq m) - H (seq n)) :=
        (inner_self_eq_sq _).symm
      have horthH' : @inner ℂ E _ (H (seq n)) (H (seq m)) = 0 := by
        rw [← inner_conj_symm, horthH, map_zero]
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re, inner_sub_left, inner_sub_right, horthH, horthH',
        sub_zero, zero_sub, inner_self_re, Complex.sub_re, Complex.neg_re] at h2
      linarith
    have hnm : ‖H (seq m)‖ = vals m := by
      rw [hseq_eig m, norm_smul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hc (hvals_gt m)).le,
        hseq_norm m, mul_one]
    have hnn : ‖H (seq n)‖ = vals n := by
      rw [hseq_eig n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hc (hvals_gt n)).le,
        hseq_norm n, mul_one]
    rw [hpyth, hnm, hnn]
    nlinarith [hvals_gt m, hvals_gt n]
  have hK : IsCompact (closure (H '' Metric.closedBall (0 : E) 1)) :=
    hHc.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, H (seq n) ∈ closure (H '' Metric.closedBall (0 : E) 1) := fun n =>
    subset_closure ⟨seq n, by simp [Metric.mem_closedBall, hseq_norm n], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (c / 2) (by positivity)
  have hm_lt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  have h1 : ‖H (seq (φ N)) - y‖ < c / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  have h2 : ‖H (seq (φ (N + 1))) - y‖ < c / 2 := by
    simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  have hclose : ‖H (seq (φ N)) - H (seq (φ (N + 1)))‖ < c := by
    calc ‖H (seq (φ N)) - H (seq (φ (N + 1)))‖
        = ‖(H (seq (φ N)) - y) - (H (seq (φ (N + 1))) - y)‖ := by abel_nf
      _ ≤ ‖H (seq (φ N)) - y‖ + ‖H (seq (φ (N + 1))) - y‖ := norm_sub_le _ _
      _ < c / 2 + c / 2 := add_lt_add h1 h2
      _ = c := by ring
  have hlb := hdist_sq (φ N) (φ (N + 1)) hm_lt
  nlinarith [norm_nonneg (H (seq (φ N)) - H (seq (φ (N + 1))))]

private lemma bessel_sum_le {k : ℕ} (e : Fin k → E) (he : Orthonormal ℂ e) (x : E) :
    ∑ i : Fin k, ‖@inner ℂ E _ (e i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : E := ∑ i : Fin k, (@inner ℂ E _ (e i) x) • e i
  let w : E := x - p
  have hw_orth : ∀ i : Fin k, @inner ℂ E _ (e i) w = 0 := by
    intro i
    simp only [w, p, inner_sub_right, inner_sum, inner_smul_right]
    have hsum : ∑ j : Fin k, @inner ℂ E _ (e j) x * @inner ℂ E _ (e i) (e j) =
        @inner ℂ E _ (e i) x := by
      have : ∀ j : Fin k, @inner ℂ E _ (e j) x * @inner ℂ E _ (e i) (e j) =
          if i = j then @inner ℂ E _ (e i) x else 0 := by
        intro j; rw [orthonormal_iff_ite.mp he i j]; split_ifs with h
        · subst h; ring
        · ring
      simp [this]
    rw [hsum, sub_self]
  have hp_w : @inner ℂ E _ p w = 0 := by
    rw [show p = ∑ i : Fin k, (@inner ℂ E _ (e i) x) • e i from rfl, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, hw_orth i, mul_zero]
  have hp_norm : (@inner ℂ E _ p p).re = ∑ i : Fin k, ‖@inner ℂ E _ (e i) x‖ ^ 2 := by
    have hcalc : @inner ℂ E _ p p = ∑ i : Fin k, ((‖@inner ℂ E _ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [show p = ∑ i : Fin k, (@inner ℂ E _ (e i) x) • e i from rfl, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_sum]
      have hterm : ∀ j : Fin k, @inner ℂ E _ (e i) ((@inner ℂ E _ (e j) x) • e j) =
          if i = j then @inner ℂ E _ (e i) x else 0 := by
        intro j; rw [inner_smul_right, orthonormal_iff_ite.mp he i j]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simpa [Complex.ofReal_pow] using Complex.conj_mul' (@inner ℂ E _ (e i) x)
    rw [hcalc, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hxw : ‖x‖ ^ 2 = (@inner ℂ E _ p p).re + ‖w‖ ^ 2 := by
    have hsplit : x = p + w := by simp [w]
    have hw_p : @inner ℂ E _ w p = 0 := by rw [← inner_conj_symm, hp_w, map_zero]
    have h := congrArg Complex.re (show ((‖x‖ ^ 2 : ℝ) : ℂ) = @inner ℂ E _ (p + w) (p + w) by
      rw [← hsplit]; exact (inner_self_eq_sq x).symm)
    simp only [Complex.ofReal_re, inner_add_left, inner_add_right, hp_w, hw_p,
      add_zero, zero_add, Complex.add_re, inner_self_re] at h
    rw [← inner_self_re p] at h
    exact h
  linarith [sq_nonneg ‖w‖]

private lemma kyFan_sum_bound {H : E →L[ℂ] E} (hHs : IsSelfAdjoint H)
    {k r : ℕ} (e : Fin k → E) (he : Orthonormal ℂ e)
    {c : ℝ} (u : Fin r → E) (μ : Fin r → ℝ)
    (hu : Orthonormal ℂ u) (hanti : Antitone μ) (hge : ∀ j, c ≤ μ j)
    (heig : ∀ j, H (u j) = (μ j : ℂ) • u j)
    (hrem : ∀ x : E, (∀ j, @inner ℂ E _ (u j) x = 0) →
      (@inner ℂ E _ x (H x)).re ≤ c * ‖x‖ ^ 2) :
    ∑ i : Fin k, (@inner ℂ E _ (e i) (H (e i))).re ≤
      (∑ j : Fin (min k r), μ (Fin.castLE (min_le_right k r) j)) +
        ((k - min k r : ℕ) : ℝ) * c := by
  have hpt : ∀ x : E, (@inner ℂ E _ x (H x)).re ≤
      ∑ j : Fin r, (μ j - c) * ‖@inner ℂ E _ (u j) x‖ ^ 2 + c * ‖x‖ ^ 2 := by
    intro x
    let p : E := ∑ j : Fin r, (@inner ℂ E _ (u j) x) • u j
    let w : E := x - p
    have hw_orth : ∀ j : Fin r, @inner ℂ E _ (u j) w = 0 := by
      intro j
      simp only [w, p, inner_sub_right, inner_sum, inner_smul_right]
      have : ∀ l : Fin r, @inner ℂ E _ (u l) x * @inner ℂ E _ (u j) (u l) =
          if j = l then @inner ℂ E _ (u j) x else 0 := by
        intro l; rw [orthonormal_iff_ite.mp hu j l]; split_ifs with h
        · subst h; ring
        · ring
      simp [this]
    have hp_w : @inner ℂ E _ p w = 0 := by
      rw [show p = ∑ j : Fin r, (@inner ℂ E _ (u j) x) • u j from rfl, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, hw_orth j, mul_zero]
    have hp_Hw : @inner ℂ E _ p (H w) = 0 := by
      rw [show p = ∑ j : Fin r, (@inner ℂ E _ (u j) x) • u j from rfl, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : @inner ℂ E _ (u j) (H w) = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, show ContinuousLinearMap.adjoint H = H from hHs,
          heig j, inner_smul_left, hw_orth j, mul_zero]
      rw [inner_smul_left, this, mul_zero]
    have hHp : H p = ∑ j : Fin r, ((@inner ℂ E _ (u j) x) * (μ j : ℂ)) • u j := by
      simp only [p, map_sum, map_smul, heig, smul_smul]
    have hw_Hp : @inner ℂ E _ w (H p) = 0 := by
      rw [hHp, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_right,
        show @inner ℂ E _ w (u j) = starRingEnd ℂ (@inner ℂ E _ (u j) w) from (inner_conj_symm w (u j)).symm,
        hw_orth j, map_zero, mul_zero]
    have hp_Hp : (@inner ℂ E _ p (H p)).re = ∑ j : Fin r, μ j * ‖@inner ℂ E _ (u j) x‖ ^ 2 := by
      have hcalc : @inner ℂ E _ p (H p) =
          ∑ j : Fin r, ((μ j * ‖@inner ℂ E _ (u j) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHp, show p = ∑ j : Fin r, (@inner ℂ E _ (u j) x) • u j from rfl, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_sum]
        have hterm : ∀ l : Fin r,
            @inner ℂ E _ (u j) ((@inner ℂ E _ (u l) x * (μ l : ℂ)) • u l) =
            if j = l then @inner ℂ E _ (u j) x * (μ j : ℂ) else 0 := by
          intro l; rw [inner_smul_right, orthonormal_iff_ite.mp hu j l]
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hc_eq : starRingEnd ℂ (@inner ℂ E _ (u j) x) * (@inner ℂ E _ (u j) x * (μ j : ℂ)) =
            (μ j : ℂ) * (starRingEnd ℂ (@inner ℂ E _ (u j) x) * @inner ℂ E _ (u j) x) := by ring
        rw [hc_eq, Complex.conj_mul']
        push_cast; ring
      rw [hcalc, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    have hp_p : (@inner ℂ E _ p p).re = ∑ j : Fin r, ‖@inner ℂ E _ (u j) x‖ ^ 2 := by
      have hcalc : @inner ℂ E _ p p = ∑ j : Fin r, ((‖@inner ℂ E _ (u j) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [show p = ∑ j : Fin r, (@inner ℂ E _ (u j) x) • u j from rfl, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_sum]
        have hterm : ∀ l : Fin r, @inner ℂ E _ (u j) ((@inner ℂ E _ (u l) x) • u l) =
            if j = l then @inner ℂ E _ (u j) x else 0 := by
          intro l; rw [inner_smul_right, orthonormal_iff_ite.mp hu j l]
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simpa [Complex.ofReal_pow] using Complex.conj_mul' (@inner ℂ E _ (u j) x)
      rw [hcalc, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    have hsplit : x = p + w := by simp [w]
    have hreH : (@inner ℂ E _ x (H x)).re =
        (@inner ℂ E _ p (H p)).re + (@inner ℂ E _ w (H w)).re := by
      conv_lhs => rw [hsplit]
      simp only [map_add, inner_add_left, inner_add_right, hp_Hw, hw_Hp, add_zero, zero_add,
        Complex.add_re]
    have hnorm : ‖w‖ ^ 2 = ‖x‖ ^ 2 - ∑ j : Fin r, ‖@inner ℂ E _ (u j) x‖ ^ 2 := by
      have hw_p : @inner ℂ E _ w p = 0 := by rw [← inner_conj_symm, hp_w, map_zero]
      have h := congrArg Complex.re (show ((‖x‖ ^ 2 : ℝ) : ℂ) = @inner ℂ E _ (p + w) (p + w) by
        rw [← hsplit]; exact (inner_self_eq_sq x).symm)
      simp only [Complex.ofReal_re, inner_add_left, inner_add_right, hp_w, hw_p,
        add_zero, zero_add, Complex.add_re, inner_self_re] at h
      rw [← inner_self_re p] at h
      linarith [hp_p]
    have hrem_w := hrem w hw_orth
    rw [hreH, hp_Hp]
    rw [hnorm] at hrem_w
    have hrhs : ∑ j : Fin r, (μ j - c) * ‖@inner ℂ E _ (u j) x‖ ^ 2 + c * ‖x‖ ^ 2 =
        ∑ j : Fin r, μ j * ‖@inner ℂ E _ (u j) x‖ ^ 2 +
          c * (‖x‖ ^ 2 - ∑ j : Fin r, ‖@inner ℂ E _ (u j) x‖ ^ 2) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    linarith
  have hsum1 : ∑ i : Fin k, (@inner ℂ E _ (e i) (H (e i))).re ≤
      ∑ j : Fin r, (μ j - c) * (∑ i : Fin k, ‖@inner ℂ E _ (u j) (e i)‖ ^ 2) + (k : ℝ) * c := by
    calc ∑ i : Fin k, (@inner ℂ E _ (e i) (H (e i))).re
        ≤ ∑ i : Fin k, (∑ j : Fin r, (μ j - c) * ‖@inner ℂ E _ (u j) (e i)‖ ^ 2 +
            c * ‖e i‖ ^ 2) := Finset.sum_le_sum fun i _ => hpt (e i)
      _ = (∑ i : Fin k, ∑ j : Fin r, (μ j - c) * ‖@inner ℂ E _ (u j) (e i)‖ ^ 2) +
            ∑ i : Fin k, c * ‖e i‖ ^ 2 := Finset.sum_add_distrib
      _ = (∑ j : Fin r, ∑ i : Fin k, (μ j - c) * ‖@inner ℂ E _ (u j) (e i)‖ ^ 2) +
            (k : ℝ) * c := by
          rw [Finset.sum_comm]; simp [he.1]
      _ = ∑ j : Fin r, (μ j - c) * (∑ i : Fin k, ‖@inner ℂ E _ (u j) (e i)‖ ^ 2) +
            (k : ℝ) * c := by
          simp_rw [← Finset.mul_sum]
  let t : Fin r → ℝ := fun j => ∑ i : Fin k, ‖@inner ℂ E _ (u j) (e i)‖ ^ 2
  let d : Fin r → ℝ := fun j => μ j - c
  have ht_nn : ∀ j, 0 ≤ t j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht_le1 : ∀ j, t j ≤ 1 := by
    intro j
    have hb := bessel_sum_le e he (u j)
    have heq : t j = ∑ i : Fin k, ‖@inner ℂ E _ (e i) (u j)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← inner_conj_symm (u j) (e i), Complex.norm_conj]
    rw [heq]; simpa [hu.1 j] using hb
  have ht_sum : ∑ j : Fin r, t j ≤ (k : ℝ) := by
    calc ∑ j : Fin r, t j
        = ∑ i : Fin k, ∑ j : Fin r, ‖@inner ℂ E _ (u j) (e i)‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ i : Fin k, ‖e i‖ ^ 2 := Finset.sum_le_sum fun i _ => bessel_sum_le u hu (e i)
      _ = (k : ℝ) := by simp [he.1]
  have hd_nn : ∀ j, 0 ≤ d j := fun j => sub_nonneg.mpr (hge j)
  have hd_anti : Antitone d := fun i j hij => sub_le_sub_right (hanti hij) c
  let m : ℕ := min k r
  let θ : ℝ := if h : m < r then d ⟨m, h⟩ else 0
  have hθ_nn : 0 ≤ θ := by
    by_cases h : m < r
    · simp only [θ, dif_pos h]; exact hd_nn ⟨m, h⟩
    · simp [θ, dif_neg h]
  have hterm_le : ∀ j : Fin r, d j * t j ≤
      (if j.val < m then d j - θ else 0) + θ * t j := by
    intro j
    by_cases hj : j.val < m
    · rw [if_pos hj]
      have hθ_le : θ ≤ d j := by
        by_cases h : m < r
        · simp only [θ, dif_pos h]
          exact hd_anti (show j ≤ ⟨m, h⟩ from Nat.le_of_lt hj)
        · simp only [θ, dif_neg h]; exact hd_nn j
      nlinarith [ht_le1 j]
    · rw [if_neg hj, zero_add]
      have hle_θ : d j ≤ θ := by
        by_cases h : m < r
        · simp only [θ, dif_pos h]
          exact hd_anti (show ⟨m, h⟩ ≤ j from Nat.le_of_not_lt hj)
        · omega
      exact mul_le_mul_of_nonneg_right hle_θ (ht_nn j)
  have hsum_d : ∑ j : Fin r, d j * t j ≤
      ∑ j : Fin m, μ (Fin.castLE (min_le_right k r) j) - (m : ℝ) * c := by
    have hsplit_sum : ∑ j : Fin r, (if j.val < m then d j - θ else 0) =
        ∑ j : Fin m, (d (Fin.castLE (min_le_right k r) j) - θ) := by
      have h1 : ∑ j : Fin r, (if j.val < m then d j - θ else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), (d j - θ) := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_bij (fun (j : Fin r) hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (fun x : Fin m => x.val) heq))
        (fun j _ => ⟨Fin.castLE (min_le_right k r) j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun j _ => rfl)
    have htail : θ * (∑ j : Fin r, t j - (m : ℝ)) ≤ 0 := by
      by_cases h : m < r
      · have hmk : m = k := by omega
        rw [hmk]
        exact mul_nonpos_of_nonneg_of_nonpos hθ_nn (sub_nonpos.mpr ht_sum)
      · simp [θ, dif_neg h]
    calc ∑ j : Fin r, d j * t j
        ≤ ∑ j : Fin r, ((if j.val < m then d j - θ else 0) + θ * t j) :=
            Finset.sum_le_sum fun j _ => hterm_le j
      _ = (∑ j : Fin r, (if j.val < m then d j - θ else 0)) + θ * ∑ j : Fin r, t j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ j : Fin m, d (Fin.castLE (min_le_right k r) j)) - (m : ℝ) * θ +
            θ * ∑ j : Fin r, t j := by
            rw [hsplit_sum, Finset.sum_sub_distrib]; simp
      _ ≤ ∑ j : Fin m, d (Fin.castLE (min_le_right k r) j) := by linarith [htail]
      _ = ∑ j : Fin m, μ (Fin.castLE (min_le_right k r) j) - (m : ℝ) * c := by
            simp [d, Finset.sum_sub_distrib]
  have hcast : ((k - m : ℕ) : ℝ) * c = (k : ℝ) * c - (m : ℝ) * c := by
    rw [Nat.cast_sub (min_le_left k r)]; ring
  change _ ≤ ∑ j : Fin m, μ (Fin.castLE (min_le_right k r) j) + ((k - m : ℕ) : ℝ) * c
  linarith [hsum1, hsum_d, hcast]

private lemma sum_roots_charpoly_eq_inner_sum {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) {k : ℕ} (hk : Module.finrank ℂ V = k)
    (lam : Fin k → ℂ) (hlam : Multiset.ofList (List.ofFn lam) = T.charpoly.roots) :
    ∃ e : Fin k → V, Orthonormal ℂ e ∧
      ∑ i : Fin k, (lam i).re = ∑ i : Fin k, (@inner ℂ V _ (e i) (T (e i))).re := by
  let b : OrthonormalBasis (Fin k) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hk)
  refine ⟨b, b.orthonormal, ?_⟩
  let M : Matrix (Fin k) (Fin k) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T
  have hcp : T.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix T b.toBasis).symm
  have hsum_c : ∑ i : Fin k, lam i = M.trace := by
    have h1 : (Multiset.ofList (List.ofFn lam)).sum = ∑ i : Fin k, lam i := by
      simp [Multiset.sum_coe, List.sum_ofFn]
    rw [← h1, hlam, hcp, Matrix.trace_eq_sum_roots_charpoly]
  have htr : M.trace = ∑ i : Fin k, @inner ℂ V _ (b i) (T (b i)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (LinearMap.toMatrix b.toBasis b.toBasis T) i i = @inner ℂ V _ (b i) (T (b i))
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rw [htr] at hsum_c
  have := congrArg Complex.re hsum_c
  simpa [Complex.re_sum] using this

private lemma charpoly_conj_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : V ≃ₗ[ℂ] W) (T : V →ₗ[ℂ] V) :
    (e.toLinearMap.comp (T.comp e.symm.toLinearMap)).charpoly = T.charpoly := by
  let b := Module.finBasis ℂ V
  let b' := b.map e
  rw [← LinearMap.charpoly_toMatrix (e.toLinearMap.comp (T.comp e.symm.toLinearMap)) b',
    ← LinearMap.charpoly_toMatrix T b]
  congr 1
  ext i j
  simp [b', LinearMap.toMatrix_apply]

private lemma charpoly_fromBlocks_zero₂₁_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly := by
  have hcm : (Matrix.fromBlocks A B 0 D).charmatrix =
      Matrix.fromBlocks A.charmatrix (-B.map Polynomial.C) 0 D.charmatrix := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₂₁]
  rfl

private lemma proj_orth_eq_sub {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (v : V) (hv : ‖v‖ = 1) (x : V) :
    let W : Submodule ℂ V := (Submodule.span ℂ {v})ᗮ
    haveI : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
    (W.orthogonalProjectionOnto x : V) = x - (@inner ℂ V _ v x) • v := by
  intro W
  haveI : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hmem_sub : x - (@inner ℂ V _ v x) • v ∈ W := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
    rw [Set.mem_singleton_iff.mp hy, inner_sub_right, inner_smul_right,
      inner_self_eq_sq, hv]
    simp
  have horth_diff : ∀ w : W, @inner ℂ V _ w.1 ((W.orthogonalProjectionOnto x : V) -
      (x - (@inner ℂ V _ v x) • v)) = 0 := by
    intro w
    rw [inner_sub_right, ← Submodule.coe_inner,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w x,
      inner_sub_right, inner_smul_right]
    have hwv : @inner ℂ V _ w.1 v = 0 := by
      rw [← inner_conj_symm, w.2 v (Submodule.subset_span (Set.mem_singleton v)), map_zero]
    rw [hwv, mul_zero, sub_zero, sub_self]
  let d : W := W.orthogonalProjectionOnto x - ⟨x - (@inner ℂ V _ v x) • v, hmem_sub⟩
  have hd0 : @inner ℂ V _ d.1 d.1 = 0 := horth_diff d
  have hd_norm : ‖d.1‖ ^ 2 = 0 := by
    have := congrArg Complex.re hd0
    rw [inner_self_re, Complex.zero_re] at this
    exact this
  have hd_eq : d.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd_norm)
  exact sub_eq_zero.mp hd_eq

private lemma charpoly_of_eigenvector_orth {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (v : V) (hv : ‖v‖ = 1) (μ : ℂ) (hTv : T v = μ • v) :
    let W : Submodule ℂ V := (Submodule.span ℂ {v})ᗮ
    haveI : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let B : W →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp (T.comp W.subtype)
    T.charpoly = (Polynomial.X - Polynomial.C μ) * B.charpoly := by
  intro W B
  haveI : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let bW := stdOrthonormalBasis ℂ W
  let m := Module.finrank ℂ W
  let f : Fin 1 ⊕ Fin m → V := Sum.elim (fun _ => v) (fun j => (bW j).1)
  have hf_orth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · have hij : i = j := Subsingleton.elim i j
      simp [f, hij, inner_self_eq_sq, hv]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      exact (bW j).2 v (Submodule.subset_span (Set.mem_singleton v))
    · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
      rw [← inner_conj_symm, (bW i).2 v (Submodule.subset_span (Set.mem_singleton v)), map_zero]
    · simp only [f, Sum.elim_inr, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp bW.orthonormal i j
  have hspan_top : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsplit : x = (@inner ℂ V _ v x) • v + (x - (@inner ℂ V _ v x) • v) := by abel
    have hmemW : x - (@inner ℂ V _ v x) • v ∈ W := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hw
      rw [Set.mem_singleton_iff.mp hy, inner_sub_right, inner_smul_right, inner_self_eq_sq, hv]
      simp
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)) ?_
    have hbmem : (⟨x - (@inner ℂ V _ v x) • v, hmemW⟩ : W) ∈
        Submodule.span ℂ (Set.range (bW : Fin m → W)) := by
      rw [show (bW : Fin m → W) = ⇑bW.toBasis from rfl, bW.toBasis.span_eq]; trivial
    have himg : ∀ y : W, y ∈ Submodule.span ℂ (Set.range (bW : Fin m → W)) →
        y.1 ∈ Submodule.span ℂ (Set.range f) := by
      intro y hy
      refine Submodule.span_induction (fun z hz => ?_) (by simp)
        (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c a _ ha => Submodule.smul_mem _ _ ha) hy
      obtain ⟨j, rfl⟩ := hz
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
    exact himg _ hbmem
  let b : OrthonormalBasis (Fin 1 ⊕ Fin m) ℂ V :=
    OrthonormalBasis.mk hf_orth (by rw [hspan_top])
  have hb_apply : ∀ idx, b idx = f idx := fun idx => congrFun (OrthonormalBasis.coe_mk hf_orth _) idx
  let M : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T
  let A : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => μ
  let Bmat : Matrix (Fin 1) (Fin m) ℂ := fun _ j => @inner ℂ V _ v (T (bW j).1)
  let D : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix bW.toBasis bW.toBasis B
  have hM_eq : M = Matrix.fromBlocks A Bmat 0 D := by
    ext (i | i) (j | j)
    · rw [Matrix.fromBlocks_apply₁₁]
      change (LinearMap.toMatrix b.toBasis b.toBasis T) (Sum.inl i) (Sum.inl j) = μ
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb_apply, hb_apply]
      change @inner ℂ V _ v (T v) = μ
      rw [hTv, inner_smul_right, inner_self_eq_sq, hv]; simp
    · rw [Matrix.fromBlocks_apply₁₂]
      change (LinearMap.toMatrix b.toBasis b.toBasis T) (Sum.inl i) (Sum.inr j) =
        @inner ℂ V _ v (T (bW j).1)
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb_apply, hb_apply]
      rfl
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change (LinearMap.toMatrix b.toBasis b.toBasis T) (Sum.inr i) (Sum.inl j) = 0
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb_apply, hb_apply]
      change @inner ℂ V _ (bW i).1 (T v) = 0
      rw [hTv, inner_smul_right,
        show @inner ℂ V _ (bW i).1 v = starRingEnd ℂ (@inner ℂ V _ v (bW i).1) from
          (inner_conj_symm _ _).symm,
        (bW i).2 v (Submodule.subset_span (Set.mem_singleton v)), map_zero, mul_zero]
    · rw [Matrix.fromBlocks_apply₂₂]
      change (LinearMap.toMatrix b.toBasis b.toBasis T) (Sum.inr i) (Sum.inr j) =
        (LinearMap.toMatrix bW.toBasis bW.toBasis B) i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hb_apply, hb_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
      change @inner ℂ V _ (bW i).1 (T (bW j).1) = @inner ℂ W _ (bW i) (W.orthogonalProjectionOnto (T (bW j).1))
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i) (T (bW j).1)).symm
  have hAcp : A.charpoly = Polynomial.X - Polynomial.C μ := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, Matrix.scalar_apply, A]
    rfl
  rw [← LinearMap.charpoly_toMatrix T b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis T = M from rfl,
    hM_eq, charpoly_fromBlocks_zero₂₁_eq, hAcp, LinearMap.charpoly_toMatrix B bW.toBasis]

private lemma exists_invariant_subspace_of_submultiset {k : ℕ} :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (lam : Fin k → ℂ),
      Multiset.ofList (List.ofFn lam) ≤ T.charpoly.roots →
      ∃ (M : Submodule ℂ V) (hM : ∀ x ∈ M, T x ∈ M),
        Module.finrank ℂ M = k ∧
        (T.restrict hM).charpoly.roots = Multiset.ofList (List.ofFn lam) := by
  induction k with
  | zero =>
    intro V _ _ _ _ T lam _
    have hbot_inv : ∀ x ∈ (⊥ : Submodule ℂ V), T x ∈ (⊥ : Submodule ℂ V) := by
      intro x hx; rw [Submodule.mem_bot] at hx ⊢; simp [hx]
    refine ⟨⊥, hbot_inv, by simp, ?_⟩
    have hdeg : (T.restrict hbot_inv).charpoly = 1 := by
      let b := Module.finBasisOfFinrankEq ℂ (⊥ : Submodule ℂ V) (finrank_bot ℂ V)
      rw [← LinearMap.charpoly_toMatrix (T.restrict hbot_inv) b, Matrix.charpoly,
        Matrix.det_isEmpty]
    simp [hdeg]
  | succ m ih =>
    intro V _ _ _ _ T lam hle
    have h0_mem : lam 0 ∈ T.charpoly.roots :=
      Multiset.mem_of_le hle (by simp [List.mem_ofFn])
    have hroot : T.charpoly.IsRoot (lam 0) := Polynomial.isRoot_of_mem_roots h0_mem
    let bV := stdOrthonormalBasis ℂ V
    have hdet0 : (Matrix.scalar (Fin (Module.finrank ℂ V)) (lam 0) -
        LinearMap.toMatrix bV.toBasis bV.toBasis T).det = 0 := by
      rw [← LinearMap.charpoly_toMatrix T bV.toBasis] at hroot
      have hmat : Matrix.scalar (Fin (Module.finrank ℂ V)) (lam 0) -
          LinearMap.toMatrix bV.toBasis bV.toBasis T =
          (Polynomial.evalRingHom (lam 0)).mapMatrix
            (LinearMap.toMatrix bV.toBasis bV.toBasis T).charmatrix := by
        ext i j
        by_cases h : i = j <;>
          simp [h, RingHom.mapMatrix_apply, Matrix.charmatrix, Matrix.scalar_apply,
            Matrix.diagonal_apply]
      rw [hmat, ← RingHom.map_det]
      exact hroot
    obtain ⟨cvec, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v0 : V := bV.toBasis.equivFun.symm cvec
    have hv0_ne : v0 ≠ 0 := fun h => hc_ne (by
      have := congrArg bV.toBasis.equivFun h
      rw [bV.toBasis.equivFun.apply_symm_apply, map_zero] at this
      exact this)
    have hTv0 : T v0 = lam 0 • v0 := by
      apply bV.toBasis.equivFun.injective
      ext i
      have hi := congrFun hmul0 i
      have hsc : (Matrix.scalar (Fin (Module.finrank ℂ V)) (lam 0)).mulVec cvec i =
          lam 0 * cvec i := by
        simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, hsc] at hi
      have hrepr : bV.toBasis.equivFun v0 = cvec := bV.toBasis.equivFun.apply_symm_apply cvec
      have hTcoord : bV.toBasis.equivFun (T v0) i =
          (LinearMap.toMatrix bV.toBasis bV.toBasis T).mulVec cvec i := by
        have h1 := LinearMap.toMatrix_mulVec_repr bV.toBasis bV.toBasis T v0
        have h2 : bV.toBasis.repr v0 = cvec := hrepr
        simpa [h2] using (congrFun h1 i).symm
      rw [hTcoord, ← hi, map_smul, Pi.smul_apply, smul_eq_mul, hrepr]
    have hvp : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
    let v : V := ((‖v0‖⁻¹ : ℝ) : ℂ) • v0
    have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, hvp.ne']
    have hTv : T v = lam 0 • v := calc
      T v = ((‖v0‖⁻¹ : ℝ) : ℂ) • T v0 := map_smul T _ v0
      _ = ((‖v0‖⁻¹ : ℝ) : ℂ) • (lam 0 • v0) := by rw [hTv0]
      _ = lam 0 • v := smul_comm _ _ _
    let W : Submodule ℂ V := (Submodule.span ℂ {v})ᗮ
    haveI : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let B : W →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp (T.comp W.subtype)
    have hcpT : T.charpoly = (Polynomial.X - Polynomial.C (lam 0)) * B.charpoly :=
      charpoly_of_eigenvector_orth T v hv1 (lam 0) hTv
    have hrootsT : T.charpoly.roots = lam 0 ::ₘ B.charpoly.roots := by
      rw [hcpT, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) B.charpoly_monic.ne_zero),
        Polynomial.roots_X_sub_C]
      simp
    have hlist_cons : Multiset.ofList (List.ofFn lam) =
        lam 0 ::ₘ Multiset.ofList (List.ofFn (fun i : Fin m => lam i.succ)) := by
      rw [List.ofFn_succ]; rfl
    have hleB : Multiset.ofList (List.ofFn (fun i : Fin m => lam i.succ)) ≤ B.charpoly.roots := by
      rw [hlist_cons, hrootsT] at hle
      rw [Multiset.le_iff_count]
      intro a
      have ha := Multiset.le_iff_count.mp hle a
      simp only [Multiset.count_cons] at ha
      split_ifs at ha <;> omega
    obtain ⟨M', hM'_inv, hM'_dim, hM'_roots⟩ := ih B (fun i => lam i.succ) hleB
    let M : Submodule ℂ V := Submodule.span ℂ {v} ⊔ M'.map W.subtype
    have hM_inv : ∀ x ∈ M, T x ∈ M := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      refine Submodule.add_mem M (Submodule.mem_sup_left ?_) ?_
      · obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp ha
        rw [map_smul, hTv, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨α * lam 0, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hb
        dsimp only [Submodule.subtype_apply]
        have hproj : (W.orthogonalProjectionOnto (T w.1) : V) =
            T w.1 - (@inner ℂ V _ v (T w.1)) • v := proj_orth_eq_sub v hv1 (T w.1)
        have hBw : B w ∈ M' := hM'_inv w hw
        have hmem_T : T w.1 = (@inner ℂ V _ v (T w.1)) • v + (B w).1 := by
          change T w.1 = (@inner ℂ V _ v (T w.1)) • v + (W.orthogonalProjectionOnto (T w.1) : V)
          rw [hproj]; abel
        rw [hmem_T]
        exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
          _, Submodule.mem_map.mpr ⟨B w, hBw, rfl⟩, rfl⟩
    have hdisj : Disjoint (Submodule.span ℂ {v}) (M'.map W.subtype) := by
      rw [disjoint_iff_inf_le]
      intro x ⟨hx1, hx2⟩
      obtain ⟨w, _, rfl⟩ := hx2
      have h0 : w.1 ∈ Submodule.span ℂ {v} ⊓ W := ⟨hx1, w.2⟩
      rw [Submodule.inf_orthogonal_eq_bot] at h0
      exact h0
    have hM_dim : Module.finrank ℂ M = m + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {v}) (M'.map W.subtype)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
      have hdim_v : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 :=
        finrank_span_singleton (fun h => by simp [h] at hv1)
      have hdim_M' : Module.finrank ℂ (M'.map W.subtype) = m := by
        rw [Submodule.finrank_map_subtype_eq, hM'_dim]
      rw [hdim_v, hdim_M', add_comm] at h1
      exact h1
    have hv_mem : v ∈ M := Submodule.mem_sup_left (Submodule.subset_span rfl)
    let vM : M := ⟨v, hv_mem⟩
    have hvM_norm : ‖vM‖ = 1 := hv1
    have hTvM : T.restrict hM_inv vM = lam 0 • vM := Subtype.ext hTv
    haveI : CompleteSpace M := FiniteDimensional.complete ℂ M
    have hcpM := charpoly_of_eigenvector_orth (T.restrict hM_inv) vM hvM_norm (lam 0) hTvM
    let WM : Submodule ℂ M := (Submodule.span ℂ {vM})ᗮ
    haveI : CompleteSpace WM := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let BM : WM →ₗ[ℂ] WM := WM.orthogonalProjectionOnto.toLinearMap.comp ((T.restrict hM_inv).comp WM.subtype)
    let hWM_equiv : M' ≃ₗ[ℂ] WM :=
      { toFun := fun w => ⟨⟨w.1.1, Submodule.mem_sup_right ⟨w.1, w.2, rfl⟩⟩, by
          rw [Submodule.mem_orthogonal]
          intro z hz
          refine Submodule.span_induction (fun y hy => ?_) (by simp)
            (fun y₁ y₂ _ _ h₁ h₂ => by rw [inner_add_left, h₁, h₂, add_zero])
            (fun c y _ h => by rw [inner_smul_left, h, mul_zero]) hz
          rw [Set.mem_singleton_iff.mp hy]
          exact w.1.2 v (Submodule.subset_span rfl)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨⟨z.1.1, by
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.1.2
          obtain ⟨w, _, rfl⟩ := hb
          have ha0 : a = 0 := by
            obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp ha
            have hz0 : @inner ℂ V _ v z.1.1 = 0 := z.2 vM (Submodule.subset_span rfl)
            rw [← hab, Submodule.subtype_apply, inner_add_right, inner_smul_right,
              inner_self_eq_sq, hv1, w.2 v (Submodule.subset_span rfl), add_zero] at hz0
            simp at hz0
            simp [hz0]
          rw [← hab, ha0, zero_add]; exact w.2⟩, by
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.1.2
          obtain ⟨w, hw, rfl⟩ := hb
          have ha0 : a = 0 := by
            obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp ha
            have hz0 : @inner ℂ V _ v z.1.1 = 0 := z.2 vM (Submodule.subset_span rfl)
            rw [← hab, Submodule.subtype_apply, inner_add_right, inner_smul_right,
              inner_self_eq_sq, hv1, w.2 v (Submodule.subset_span rfl), add_zero] at hz0
            simp at hz0
            simp [hz0]
          have heqW : (⟨z.1.1, by rw [← hab, ha0, zero_add]; exact w.2⟩ : W) = w :=
            Subtype.ext (by rw [← hab, Submodule.subtype_apply, ha0, zero_add])
          rw [heqW]; exact hw⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hBM_conj : BM = hWM_equiv.toLinearMap.comp ((B.restrict hM'_inv).comp hWM_equiv.symm.toLinearMap) := by
      ext z
      have hval : (hWM_equiv (B.restrict hM'_inv (hWM_equiv.symm z))).1.1 =
          T z.1.1 - (@inner ℂ V _ v (T z.1.1)) • v := by
        have hstep : (hWM_equiv (B.restrict hM'_inv (hWM_equiv.symm z))).1.1 =
            (W.orthogonalProjectionOnto (T z.1.1) : V) := rfl
        rw [hstep]
        exact proj_orth_eq_sub v hv1 (T z.1.1)
      have hvalM : (WM.orthogonalProjectionOnto ((T.restrict hM_inv) z.1)).1.1 =
          T z.1.1 - (@inner ℂ V _ v (T z.1.1)) • v :=
        congrArg Subtype.val (proj_orth_eq_sub vM hvM_norm ((T.restrict hM_inv) z.1))
      change (WM.orthogonalProjectionOnto ((T.restrict hM_inv) z.1)).1.1 =
        (hWM_equiv (B.restrict hM'_inv (hWM_equiv.symm z))).1.1
      exact hvalM.trans hval.symm
    have hBM_cp : BM.charpoly = (B.restrict hM'_inv).charpoly := by
      rw [hBM_conj]
      exact charpoly_conj_equiv hWM_equiv (B.restrict hM'_inv)
    refine ⟨M, hM_inv, hM_dim, ?_⟩
    rw [hcpM, hBM_cp,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (B.restrict hM'_inv).charpoly_monic.ne_zero),
      Polynomial.roots_X_sub_C, hM'_roots, hlist_cons]
    simp

private noncomputable def shiftFun (N : Option ℕ) (x : lp (fun _ : ℕ => ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
    match N with
    | none => (1 / ((n : ℂ) + 1)) * x n
    | some m => if n < m then (1 / ((n : ℂ) + 1)) * x n else 0

private lemma shift_wt_le (n : ℕ) : ‖(1 / ((n : ℂ) + 1))‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith) hpos.le

private lemma shift_coord_le (N : Option ℕ) (x : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    ‖shiftFun N x (n + 1)‖ ≤ ‖x n‖ := by
  cases N with
  | none =>
    simp only [shiftFun, norm_mul]
    calc ‖(1 / ((n : ℂ) + 1))‖ * ‖x n‖ ≤ 1 * ‖x n‖ :=
        mul_le_mul_of_nonneg_right (shift_wt_le n) (norm_nonneg _)
      _ = ‖x n‖ := one_mul _
  | some m =>
    simp only [shiftFun]
    split_ifs
    · simp only [norm_mul]
      calc ‖(1 / ((n : ℂ) + 1))‖ * ‖x n‖ ≤ 1 * ‖x n‖ :=
          mul_le_mul_of_nonneg_right (shift_wt_le n) (norm_nonneg _)
        _ = ‖x n‖ := one_mul _
    · simp [norm_nonneg]

private lemma shift_mem (N : Option ℕ) (x : lp (fun _ : ℕ => ℂ) 2) : Memℓp (shiftFun N x) 2 := by
  refine memℓp_gen ?_
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp x).summable hpos
  have hsum1 : Summable (fun n : ℕ => ‖shiftFun N x (n + 1)‖ ^ (2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => Real.rpow_le_rpow (norm_nonneg _) (shift_coord_le N x n) (by norm_num)) hsum
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  exact (summable_nat_add_iff 1).mp hsum1

private noncomputable def shiftCLM (N : Option ℕ) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨shiftFun N x, shift_mem N x⟩
      map_add' := fun x y => by
        ext k; cases k with
        | zero => change (0 : ℂ) = 0 + 0; simp
        | succ n =>
          change shiftFun N (x + y) (n + 1) = shiftFun N x (n + 1) + shiftFun N y (n + 1)
          cases N with
          | none => simp [shiftFun, mul_add]
          | some m => simp only [shiftFun]; split_ifs <;> simp [mul_add]
      map_smul' := fun c x => by
        ext k; cases k with
        | zero => change (0 : ℂ) = c * 0; simp
        | succ n =>
          change shiftFun N (c • x) (n + 1) = c * shiftFun N x (n + 1)
          cases N with
          | none => simp [shiftFun]; ring
          | some m => simp only [shiftFun]; split_ifs <;> simp [mul_left_comm] }
    1
    (fun x => by
      rw [one_mul]
      have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hsum_x : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp x).summable hpos
      have hsum_sx : Summable (fun k : ℕ => ‖shiftFun N x k‖ ^ (2 : ℝ)) := by
        simpa using (shift_mem N x).summable hpos
      change ∑' k : ℕ, ‖shiftFun N x k‖ ^ (2 : ℝ) ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)
      rw [hsum_sx.tsum_eq_zero_add]
      simp only [shiftFun, norm_zero, show (0 : ℝ) ^ (2 : ℝ) = 0 by norm_num, zero_add]
      exact Summable.tsum_le_tsum
        (fun n => Real.rpow_le_rpow (norm_nonneg _) (shift_coord_le N x n) (by norm_num))
        ((summable_nat_add_iff 1).mpr hsum_sx) hsum_x)

private lemma shiftCLM_apply (N : Option ℕ) (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    (shiftCLM N x) k = shiftFun N x k := rfl

private lemma compact_no_eigenvalue :
    ∃ S : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      IsCompactOperator (S : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2) ∧
      ¬IsSelfAdjoint S ∧
      ∀ μ : ℂ, ¬Module.End.HasEigenvalue S.toLinearMap μ := by
  let S : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := shiftCLM none
  let SN : ℕ → lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := fun m => shiftCLM (some m)
  have hS_norm_diff : ∀ m : ℕ, ‖S - SN m‖ ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsq : ‖(S - SN m) x‖ ^ 2 ≤ ((1 / ((m : ℝ) + 1)) * ‖x‖) ^ 2 := by
      have h1 : ‖(S - SN m) x‖ ^ (2 : ℝ) = ∑' k : ℕ, ‖((S - SN m) x) k‖ ^ (2 : ℝ) := by
        rw [lp.norm_eq_tsum_rpow hpos, ← Real.rpow_mul (tsum_nonneg fun _ => by positivity)]
        norm_num
      have h2 : ‖x‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        rw [lp.norm_eq_tsum_rpow hpos, ← Real.rpow_mul (tsum_nonneg fun _ => by positivity)]
        norm_num
      have hsum_d : Summable (fun k : ℕ => ‖((S - SN m) x) k‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp ((S - SN m) x)).summable hpos
      have hsum_x : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp x).summable hpos
      have hbound : ∑' k : ℕ, ‖((S - SN m) x) k‖ ^ (2 : ℝ) ≤
          (1 / ((m : ℝ) + 1)) ^ (2 : ℝ) * ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        rw [hsum_d.tsum_eq_zero_add]
        have hz : ((S - SN m) x) 0 = 0 := by
          change (shiftCLM none x) 0 - (shiftCLM (some m) x) 0 = 0
          rw [shiftCLM_apply, shiftCLM_apply]; simp [shiftFun]
        simp only [hz, norm_zero, show (0 : ℝ) ^ (2 : ℝ) = 0 by norm_num, zero_add]
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 1).mpr hsum_d)
          (hsum_x.mul_left _)
        have hcoord : ‖((S - SN m) x) (n + 1)‖ ≤ (1 / ((m : ℝ) + 1)) * ‖x n‖ := by
          change ‖(shiftCLM none x) (n + 1) - (shiftCLM (some m) x) (n + 1)‖ ≤ _
          rw [shiftCLM_apply, shiftCLM_apply]
          simp only [shiftFun]
          by_cases hlt : n < m
          · rw [if_pos hlt, sub_self, norm_zero]; positivity
          · rw [if_neg hlt, sub_zero, norm_mul]
            have hle_wt : ‖(1 / ((n : ℂ) + 1))‖ ≤ 1 / ((m : ℝ) + 1) := by
              rw [show (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_lt hlt))
            exact mul_le_mul_of_nonneg_right hle_wt (norm_nonneg _)
        calc ‖((S - SN m) x) (n + 1)‖ ^ (2 : ℝ)
            ≤ ((1 / ((m : ℝ) + 1)) * ‖x n‖) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hcoord (by norm_num)
          _ = (1 / ((m : ℝ) + 1)) ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ) :=
              Real.mul_rpow (by positivity) (norm_nonneg _)
      have hcast1 : ‖(S - SN m) x‖ ^ 2 = ‖(S - SN m) x‖ ^ (2 : ℝ) := by norm_cast
      have hcast2 : ((1 / ((m : ℝ) + 1)) * ‖x‖) ^ 2 =
          (1 / ((m : ℝ) + 1)) ^ (2 : ℝ) * ‖x‖ ^ (2 : ℝ) := by
        rw [mul_pow]; norm_cast
      rw [hcast1, hcast2, h1, h2]
      exact hbound
    nlinarith [norm_nonneg ((S - SN m) x), mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1)) (norm_nonneg x)]
  have hSN_compact : ∀ m : ℕ, IsCompactOperator (SN m : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2) := by
    intro m
    let Vm : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
      Submodule.span ℂ (Set.image (fun j : Fin m => lp.single 2 (j.val + 1) (1 : ℂ)) Set.univ)
    haveI : FiniteDimensional ℂ Vm := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    haveI : ProperSpace Vm := FiniteDimensional.proper ℂ Vm
    have hmemV : ∀ x : lp (fun _ : ℕ => ℂ) 2, SN m x ∈ Vm := by
      intro x
      have heq : SN m x = ∑ j : Fin m, ((1 / ((j.val : ℂ) + 1)) * x j.val) • lp.single 2 (j.val + 1) (1 : ℂ) := by
        ext k
        simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply, Pi.single_apply]
        change (shiftCLM (some m) x) k = _
        rw [shiftCLM_apply]
        cases k with
        | zero => simp [shiftFun]
        | succ n =>
          simp only [shiftFun]
          by_cases hlt : n < m
          · rw [if_pos hlt]
            have hterm : ∀ j : Fin m,
                (1 / ((j.val : ℂ) + 1)) * x j.val * (if n + 1 = j.val + 1 then (1 : ℂ) else 0) =
                if (⟨n, hlt⟩ : Fin m) = j then (1 / ((n : ℂ) + 1)) * x n else 0 := by
              intro j
              by_cases heqj : n = j.val
              · subst heqj; simp
              · have h1 : n + 1 ≠ j.val + 1 := by omega
                have h2 : (⟨n, hlt⟩ : Fin m) ≠ j := fun h => heqj (congrArg Fin.val h)
                rw [if_neg h1, if_neg h2, mul_zero]
            simp_rw [hterm]
            simp
          · rw [if_neg hlt]
            refine (Finset.sum_eq_zero fun j _ => ?_).symm
            have hne : n + 1 ≠ j.val + 1 := by omega
            rw [if_neg hne, mul_zero]
      rw [heq]
      exact Submodule.sum_mem Vm fun j _ =>
        Submodule.smul_mem Vm _ (Submodule.subset_span ⟨j, Set.mem_univ _, rfl⟩)
    change IsCompactOperator (SN m).toLinearMap
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
    have hK : IsCompact ((Subtype.val : Vm → lp (fun _ : ℕ => ℂ) 2) '' Metric.closedBall (0 : Vm) ‖SN m‖) :=
      (isCompact_closedBall (0 : Vm) ‖SN m‖).image continuous_subtype_val
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨SN m x, hmemV x⟩, ?_, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (SN m).le_opNorm x |>.trans (by nlinarith [norm_nonneg (SN m)])
  have hS_lim : Filter.Tendsto SN Filter.atTop (nhds S) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinf : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hdiv0 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hinf
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by
      rw [norm_sub_rev]; exact hS_norm_diff m) hdiv0
  have hS_compact : IsCompactOperator (S : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2) :=
    isCompactOperator_of_tendsto hS_lim (Filter.Eventually.of_forall hSN_compact)
  have hS_not_sa : ¬IsSelfAdjoint S := by
    intro hsa
    let e0 : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 0 (1 : ℂ)
    let e1 : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 1 (1 : ℂ)
    have hsym : @inner ℂ (lp (fun _ : ℕ => ℂ) 2) _ (S e0) e1 =
        @inner ℂ (lp (fun _ : ℕ => ℂ) 2) _ e0 (S e1) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show ContinuousLinearMap.adjoint S = S from hsa]
    have hlhs : @inner ℂ (lp (fun _ : ℕ => ℂ) 2) _ (S e0) e1 = 1 := by
      rw [lp.inner_eq_tsum]
      have : ∀ k : ℕ, @inner ℂ ℂ _ ((S e0) k) (e1 k) = if k = 1 then 1 else 0 := by
        intro k; change @inner ℂ ℂ _ ((shiftCLM none e0) k) (e1 k) = _
        rw [shiftCLM_apply]
        cases k with
        | zero => simp [shiftFun, e1, lp.single_apply]
        | succ n =>
          cases n with
          | zero => simp [shiftFun, e0, e1, lp.single_apply]
          | succ m => simp [shiftFun, e0, e1, lp.single_apply]
      simp_rw [this]
      rw [tsum_ite_eq]
    have hrhs : @inner ℂ (lp (fun _ : ℕ => ℂ) 2) _ e0 (S e1) = 0 := by
      rw [lp.inner_eq_tsum]
      have : ∀ k : ℕ, @inner ℂ ℂ _ (e0 k) ((S e1) k) = 0 := by
        intro k; change @inner ℂ ℂ _ (e0 k) ((shiftCLM none e1) k) = 0
        rw [shiftCLM_apply]
        cases k with
        | zero => simp [shiftFun, e0, lp.single_apply]
        | succ n => simp [e0, lp.single_apply]
      simp_rw [this]
      exact tsum_zero
    rw [hlhs, hrhs] at hsym
    exact one_ne_zero hsym
  have hS_no_eig : ∀ μ : ℂ, ¬Module.End.HasEigenvalue S.toLinearMap μ := by
    intro μ heig
    obtain ⟨x, hx_eig, hx_ne⟩ := heig.exists_hasEigenvector
    have hx_eq : S x = μ • x := Module.End.mem_eigenspace_iff.mp hx_eig
    have hcoord : ∀ k : ℕ, shiftFun none x k = μ * x k := fun k => by
      have := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f k) hx_eq
      change (shiftCLM none x) k = μ * x k at this
      rwa [shiftCLM_apply] at this
    by_cases hμ : μ = 0
    · apply hx_ne
      ext n
      have h := hcoord (n + 1)
      simp only [shiftFun, hμ, zero_mul] at h
      have hne : (1 / ((n : ℂ) + 1)) ≠ 0 :=
        one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      exact (mul_eq_zero.mp h).resolve_left hne
    · have hex_nz : ∃ n : ℕ, x n ≠ 0 := by
        by_contra hall; push_neg at hall; exact hx_ne (by ext n; exact hall n)
      classical
      let m := Nat.find hex_nz
      have hm_nz : x m ≠ 0 := Nat.find_spec hex_nz
      cases hm : m with
      | zero =>
        have h := hcoord 0
        simp only [shiftFun] at h
        have hx0 : x 0 = 0 := (mul_eq_zero.mp h.symm).resolve_left hμ
        exact hm_nz (by simpa [hm] using hx0)
      | succ k =>
        have hk_zero : x k = 0 := by
          by_contra hk_nz
          have := Nat.find_min' hex_nz hk_nz
          omega
        have h := hcoord (k + 1)
        simp only [shiftFun, hk_zero, mul_zero] at h
        have hxk1 : x (k + 1) = 0 := (mul_eq_zero.mp h.symm).resolve_left hμ
        exact hm_nz (by simpa [hm] using hxk1)
  exact ⟨S, hS_compact, hS_not_sa, hS_no_eig⟩

end CompactHelpers

end OMA301063

theorem OMA.solution : type_of% @OMA.S_mo_301063_c2.main := by
  open OMA.S_mo_301063_c2 OMA301063 in
  refine ⟨?_, ?_, ?_, compact_no_eigenvalue⟩
  · -- Part 1: trace identity
    intro n A
    simp only [matSymPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
      smul_eq_mul]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  · -- Part 2: finite-matrix Horn-Johnson (3.3.33)
    intro n A k hk hH mu σ hanti hmu
    let E := EuclideanSpace ℂ (Fin n)
    let Aop : E →L[ℂ] E := (Matrix.toEuclideanLin A).toContinuousLinearMap
    let Hop : E →L[ℂ] E := (Matrix.toEuclideanLin (matSymPart A)).toContinuousLinearMap
    have hA_adj : ContinuousLinearMap.adjoint Aop =
        (Matrix.toEuclideanLin (Matrix.conjTranspose A)).toContinuousLinearMap := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      change @inner ℂ E _ (WithLp.toLp 2 (A.conjTranspose.mulVec x.ofLp)) y =
        @inner ℂ E _ x (WithLp.toLp 2 (A.mulVec y.ofLp))
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct y.ofLp (star (A.conjTranspose.mulVec x.ofLp)) =
        dotProduct (A.mulVec y.ofLp) (star x.ofLp)
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
        dotProduct_comm (A.mulVec y.ofLp), Matrix.dotProduct_mulVec]
    have hsym_eq : symPart Aop = Hop := by
      rw [symPart, hA_adj]
      ext x i
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
      change (1 / 2 : ℂ) * (A.mulVec x.ofLp i + (Matrix.conjTranspose A).mulVec x.ofLp i) =
        (((1 / 2 : ℂ) • (A + Matrix.conjTranspose A)).mulVec x.ofLp) i
      rw [Matrix.smul_mulVec, Matrix.add_mulVec]
      rfl
    have hHs : IsSelfAdjoint (symPart Aop) := symPart_isSelfAdjoint Aop
    let bFull : OrthonormalBasis (Fin n) ℂ E := hH.eigenvectorBasis.reindex σ.symm
    let uFull : Fin n → E := fun i => bFull i
    have huFull_orth : Orthonormal ℂ uFull := bFull.orthonormal
    have huFull_eig : ∀ i : Fin n, symPart Aop (uFull i) = (mu i : ℂ) • uFull i := by
      intro i
      rw [hsym_eq, hmu i]
      have hu : uFull i = hH.eigenvectorBasis (σ i) := by
        simp [uFull, bFull, OrthonormalBasis.reindex_apply]
      rw [hu]
      have hvec : (Hop (hH.eigenvectorBasis (σ i))).ofLp =
          (matSymPart A).mulVec (hH.eigenvectorBasis (σ i)).ofLp := by
        dsimp only [Hop, LinearMap.coe_toContinuousLinearMap']
        rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      ext j
      rw [hvec, hH.mulVec_eigenvectorBasis (σ i)]
      change hH.eigenvalues (σ i) • (hH.eigenvectorBasis (σ i)).ofLp j =
        (hH.eigenvalues (σ i) : ℂ) * (hH.eigenvectorBasis (σ i)).ofLp j
      exact Complex.real_smul
    constructor
    · intro lam hlam
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hcp_eq : (Matrix.toEuclideanLin A).charpoly = A.charpoly := by
          rw [← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin A)
            (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]
          congr 1; ext i j
          simp [LinearMap.toMatrix_apply, Matrix.toEuclideanLin_apply, EuclideanSpace.basisFun_apply]
        have hlam' : Multiset.ofList (List.ofFn lam) ≤ (Matrix.toEuclideanLin A).charpoly.roots := by
          rwa [hcp_eq]
        obtain ⟨M, hM_inv, hM_dim, hM_roots⟩ :=
          exists_invariant_subspace_of_submultiset (Matrix.toEuclideanLin A) lam hlam'
        obtain ⟨e, he_orth, hsum_eq⟩ :=
          sum_roots_charpoly_eq_inner_sum ((Matrix.toEuclideanLin A).restrict hM_inv) hM_dim lam hM_roots.symm
        let eE : Fin k → E := fun i => (e i).1
        have heE_orth : Orthonormal ℂ eE := by
          rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp he_orth i j
        have hsum_sym : ∑ i : Fin k, (lam i).re =
            ∑ i : Fin k, (@inner ℂ E _ (eE i) (symPart Aop (eE i))).re := by
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [eE, Aop] using (re_inner_symPart Aop (eE i)).symm
        let c : ℝ := mu ⟨k - 1, by omega⟩
        let uK : Fin k → E := fun j => uFull (Fin.castLE hk j)
        let muK : Fin k → ℝ := fun j => mu (Fin.castLE hk j)
        have huK_orth : Orthonormal ℂ uK := by
          rw [orthonormal_iff_ite]; intro i j
          simpa [uK, Fin.castLE_inj] using
            orthonormal_iff_ite.mp huFull_orth (Fin.castLE hk i) (Fin.castLE hk j)
        have hmuK_anti : Antitone muK := fun i j hij =>
          hanti (show (Fin.castLE hk i : Fin n) ≤ Fin.castLE hk j from hij)
        have hmuK_ge : ∀ j : Fin k, c ≤ muK j := fun j =>
          hanti (Fin.mk_le_mk.mpr (by have := j.isLt; omega))
        have hmuK_eig : ∀ j : Fin k, symPart Aop (uK j) = (muK j : ℂ) • uK j := fun j =>
          huFull_eig (Fin.castLE hk j)
        have hrem : ∀ x : E, (∀ j : Fin k, @inner ℂ E _ (uK j) x = 0) →
            (@inner ℂ E _ x (symPart Aop x)).re ≤ c * ‖x‖ ^ 2 := by
          intro x hx
          have hHx : symPart Aop x =
              ∑ i : Fin n, ((@inner ℂ E _ (uFull i) x) * (mu i : ℂ)) • uFull i := by
            conv_lhs => rw [← bFull.sum_repr' x]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, show bFull i = uFull i from rfl, huFull_eig i, smul_smul]
          have hre_eq : (@inner ℂ E _ x (symPart Aop x)).re =
              ∑ i : Fin n, mu i * ‖@inner ℂ E _ (uFull i) x‖ ^ 2 := by
            rw [hHx, inner_sum]
            have hterm : ∀ i : Fin n,
                (@inner ℂ E _ x (((@inner ℂ E _ (uFull i) x) * (mu i : ℂ)) • uFull i)).re =
                mu i * ‖@inner ℂ E _ (uFull i) x‖ ^ 2 := by
              intro i
              rw [inner_smul_right,
                show @inner ℂ E _ x (uFull i) = starRingEnd ℂ (@inner ℂ E _ (uFull i) x) from
                  (inner_conj_symm x (uFull i)).symm]
              have : (@inner ℂ E _ (uFull i) x * (mu i : ℂ)) *
                  starRingEnd ℂ (@inner ℂ E _ (uFull i) x) =
                  ((mu i * ‖@inner ℂ E _ (uFull i) x‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm _ (mu i : ℂ), mul_assoc, Complex.mul_conj']
                push_cast; rfl
              rw [this, Complex.ofReal_re]
            rw [Complex.re_sum]
            exact Finset.sum_congr rfl fun i _ => hterm i
          have hparseval : ∑ i : Fin n, ‖@inner ℂ E _ (uFull i) x‖ ^ 2 = ‖x‖ ^ 2 := by
            have := bFull.sum_sq_norm_inner_right x
            simpa [bFull, uFull] using this
          rw [hre_eq, ← hparseval, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i.val < k
          · have h0 := hx ⟨i.val, hi⟩
            simp [uK] at h0
            simp [h0]
          · exact mul_le_mul_of_nonneg_right
              (hanti (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
        rw [hsum_sym]
        have hkf := kyFan_sum_bound hHs eE heE_orth uK muK huK_orth hmuK_anti hmuK_ge hmuK_eig hrem
        have hsum_eq' : ∑ j : Fin (min k k), muK (Fin.castLE (min_le_right k k) j) =
            ∑ j : Fin k, mu (Fin.castLE hk j) :=
          Finset.sum_bij (fun (j : Fin (min k k)) _ => ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left k k)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
            (fun j _ => ⟨⟨j.val, by rw [Nat.min_self]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hsub0 : ((k - min k k : ℕ) : ℝ) * c = 0 := by
          rw [Nat.min_self, Nat.sub_self]; simp
        linarith [hkf, hsum_eq', hsub0]
    · intro lam hlam
      have hsum_c : ∑ i : Fin n, lam i = A.trace := by
        have h1 : (Multiset.ofList (List.ofFn lam)).sum = ∑ i : Fin n, lam i := by
          simp [Multiset.sum_coe, List.sum_ofFn]
        rw [← h1, hlam, ← Matrix.trace_eq_sum_roots_charpoly]
      have htr_re : (A.trace).re = ((matSymPart A).trace).re := by
        simp only [matSymPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
          smul_eq_mul]
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      have hH_tr : ((matSymPart A).trace).re = ∑ i : Fin n, mu i := by
        have h1 : (matSymPart A).trace = ∑ i : Fin n, (hH.eigenvalues i : ℂ) :=
          hH.trace_eq_sum_eigenvalues
        have h2 := congrArg Complex.re h1
        simp only [Complex.re_sum, Complex.ofReal_re] at h2
        rw [h2]
        exact (Equiv.sum_comp σ hH.eigenvalues).symm.trans
          (Finset.sum_congr rfl fun i _ => (hmu i).symm)
      have := congrArg Complex.re hsum_c
      simp only [Complex.re_sum] at this
      rw [this, htr_re, hH_tr]
  · -- Part 3: compact operators on complex Hilbert spaces
    intro E _ _ _ A hAc
    have hHc := isCompactOperator_symPart hAc
    have hHs := symPart_isSelfAdjoint A
    refine ⟨hHc, hHs, fun c hc => exists_threshold_basis hHc hHs hc, ?_⟩
    intro k M _ hM_inv hM_dim lam hlam
    haveI : CompleteSpace M := FiniteDimensional.complete ℂ M
    obtain ⟨eM, heM_orth, hsum_eq⟩ :=
      sum_roots_charpoly_eq_inner_sum (A.toLinearMap.restrict hM_inv) hM_dim lam hlam
    let e : Fin k → E := fun i => (eM i).1
    have he_orth : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp heM_orth i j
    have hsum_sym : ∑ i : Fin k, (lam i).re =
        ∑ i : Fin k, (@inner ℂ E _ (e i) (symPart A (e i))).re := by
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [e] using (re_inner_symPart A (e i)).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c r u μ hu hanti hge heig hrem
      rw [hsum_sym]
      exact kyFan_sum_bound hHs e he_orth u μ hu hanti hge heig hrem
    · intro r hkr c u μ hu hanti hge heig hrem
      rw [hsum_sym]
      have hkf := kyFan_sum_bound hHs e he_orth u μ hu hanti hge heig hrem
      have hsum_eq' : ∑ j : Fin (min k r), μ (Fin.castLE (min_le_right k r) j) =
          ∑ j : Fin k, μ (Fin.castLE hkr j) :=
        Finset.sum_bij (fun (j : Fin (min k r)) _ => ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left k r)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
          (fun j _ => ⟨⟨j.val, by rw [Nat.min_eq_left hkr]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hsub0 : ((k - min k r : ℕ) : ℝ) * c = 0 := by
        rw [Nat.min_eq_left hkr, Nat.sub_self]; simp
      linarith [hkf, hsum_eq', hsub0]
    · let S : Set ℝ := {s : ℝ | ∃ f : Fin k → E, Orthonormal ℂ f ∧
          s = ∑ i : Fin k, (@inner ℂ E _ (f i) (symPart A (f i))).re}
      have hmem : ∑ i : Fin k, (lam i).re ∈ S := ⟨e, he_orth, hsum_sym⟩
      have hbdd : BddAbove S := by
        refine ⟨(k : ℝ) * ‖symPart A‖, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        calc ∑ i : Fin k, (@inner ℂ E _ (f i) (symPart A (f i))).re
            ≤ ∑ i : Fin k, ‖symPart A‖ := Finset.sum_le_sum fun i _ => by
                calc (@inner ℂ E _ (f i) (symPart A (f i))).re
                    ≤ ‖@inner ℂ E _ (f i) (symPart A (f i))‖ := Complex.re_le_norm _
                  _ ≤ ‖f i‖ * ‖symPart A (f i)‖ := norm_inner_le_norm _ _
                  _ ≤ ‖f i‖ * (‖symPart A‖ * ‖f i‖) :=
                      mul_le_mul_of_nonneg_left ((symPart A).le_opNorm _) (norm_nonneg _)
                  _ = ‖symPart A‖ := by rw [hf.1 i]; ring
          _ = (k : ℝ) * ‖symPart A‖ := by simp
      exact le_csSup hbdd hmem
    · intro hnp
      rw [hsum_sym]
      exact Finset.sum_nonpos fun i _ => hnp (e i)
