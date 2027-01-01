import OMAStatements.S_arxiv_2201_03978_c2
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978_c2.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence transport force k ν ε β C N hk hν hε hβ hN
    hskew hbd hP his u₀ u uε p hu hdiv hpen
  set M : ℝ := C ^ 2 / k + N + ν with hM
  have hM0 : 0 < M := by positivity
  set e : X := u - uε with he
  set d : D := divergence uε with hd
  set q : D := p - (-(1 / ε)) • d with hq
  have hde : divergence e = -d := by rw [he, map_sub, hdiv, zero_sub]
  -- the error equation
  have herr : ∀ v, ⟪q, divergence v⟫ =
      ⟪velocity e, velocity v⟫ / k + transport e v + ν * ⟪gradient e, gradient v⟫ := by
    intro v
    have h1 := hu v
    have h2 := hpen v
    simp only [hq, he, map_sub, inner_sub_left, LinearMap.sub_apply, real_inner_smul_left]
      at h1 h2 ⊢
    have : -(1 / ε) * ⟪d, divergence v⟫ = -(⟪d, divergence v⟫ / ε) := by ring
    rw [this]
    have h3 : (⟪velocity u, velocity v⟫ - ⟪velocity uε, velocity v⟫) / k =
      (⟪velocity u, velocity v⟫ - ⟪velocity u₀, velocity v⟫) / k -
      (⟪velocity uε, velocity v⟫ - ⟪velocity u₀, velocity v⟫) / k := by ring
    rw [h3]
    linarith
  -- pressure error bounded by velocity error
  have hpv : β * ‖q‖ ≤ M * ‖gradient e‖ := by
    refine his q _ (by positivity) fun v => ?_
    rw [herr v]
    have a1 : ⟪velocity e, velocity v⟫ ≤ C ^ 2 * ‖gradient e‖ * ‖gradient v‖ :=
      calc _ ≤ ‖velocity e‖ * ‖velocity v‖ := real_inner_le_norm _ _
        _ ≤ (C * ‖gradient e‖) * (C * ‖gradient v‖) :=
          mul_le_mul (hP e) (hP v) (norm_nonneg _) ((norm_nonneg _).trans (hP e))
        _ = _ := by ring
    have a2 := (le_abs_self _).trans (hbd e v)
    have a3 := mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient e) (gradient v)) hν.le
    have a4 := div_le_div_of_nonneg_right a1 hk.le
    have : M * ‖gradient e‖ * ‖gradient v‖ = C ^ 2 * ‖gradient e‖ * ‖gradient v‖ / k +
      N * ‖gradient e‖ * ‖gradient v‖ + ν * (‖gradient e‖ * ‖gradient v‖) := by rw [hM]; ring
    rw [this]
    linarith
  -- energy of the error
  have hen : ν * ‖gradient e‖ ^ 2 ≤ -⟪q, d⟫ := by
    have h := herr e
    rw [hde, inner_neg_right, hskew, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have : 0 ≤ ‖velocity e‖ ^ 2 / k := by positivity
    linarith
  have hqd : -⟪q, d⟫ ≤ ‖q‖ * ‖d‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h1 : ‖gradient e‖ ≤ M / (ν * β) * ‖d‖ := by
    rcases (norm_nonneg (gradient e)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ h0
      have b1 := mul_le_mul_of_nonneg_left (hen.trans hqd) hβ.le
      have b2 := mul_le_mul_of_nonneg_right hpv (norm_nonneg d)
      nlinarith
  have h2 : ‖q‖ ≤ M ^ 2 / (ν * β ^ 2) * ‖d‖ := by
    have h := hpv.trans (mul_le_mul_of_nonneg_left h1 hM0.le)
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hβ
    field_simp
  have h3 : ‖d‖ ≤ ε * ‖p‖ := by
    have h : 0 ≤ -⟪q, d⟫ := le_trans (by positivity) hen
    rw [hq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have h' : ‖d‖ ^ 2 / ε ≤ ‖p‖ * ‖d‖ := by
      have := (neg_le_abs _).trans (abs_real_inner_le_norm p d)
      have e1 : -(1 / ε) * ‖d‖ ^ 2 = -(‖d‖ ^ 2 / ε) := by ring
      rw [e1] at h
      linarith
    rcases (norm_nonneg d).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [div_le_iff₀ hε] at h'
      refine le_of_mul_le_mul_right ?_ h0
      nlinarith
  refine ⟨h1, h2, h3, h2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
