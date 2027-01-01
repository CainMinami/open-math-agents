import OMAStatements.S_arxiv_1810_03358_c2
import Mathlib

namespace P181003358
open OMA.S_arxiv_1810_03358_c2 Filter Topology
open scoped InnerProductSpace

variable {m : ℕ}

/-- The quadratic upper bound for a function with `L`-Lipschitz gradient. -/
lemma quad (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ) (hE : Differentiable ℝ E)
    (hL : ∀ x y, ‖gradient E x - gradient E y‖ ≤ L * ‖x - y‖) (x d : EuclideanSpace ℝ (Fin m)) :
    E (x + d) ≤ E x + ⟪gradient E x, d⟫_ℝ + L / 2 * ‖d‖ ^ 2 := by
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => E (x + t • d)) ⟪gradient E (x + t • d), d⟫_ℝ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h2 := (hasGradientAt_iff_hasFDerivAt.1 (hE (x + t • d)).hasGradientAt).comp_hasDerivAt t h1
    rwa [InnerProductSpace.toDual_apply_apply] at h2
  let F := fun t : ℝ => E (x + t • d) - t * ⟪gradient E x, d⟫_ℝ - (L / 2 * ‖d‖ ^ 2) * t ^ 2
  have hF : ∀ t, HasDerivAt F (⟪gradient E (x + t • d), d⟫_ℝ - ⟪gradient E x, d⟫_ℝ -
      (L / 2 * ‖d‖ ^ 2) * (2 * t)) t := by
    intro t
    have := ((hp t).sub (hasDerivAt_mul_const ⟪gradient E x, d⟫_ℝ)).sub
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖d‖ ^ 2))
    exact this.congr_deriv (by norm_num)
  have ha : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hF t).deriv, ← inner_sub_left]
    have h1 := hL (x + t • d) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h1
    have h2 := (real_inner_le_norm (gradient E (x + t • d) - gradient E x) d).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg d))
    nlinarith
  have h := ha (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  simp only [F] at h
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  linarith

lemma step (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ) (hL0 : 0 < L) (hE : Differentiable ℝ E)
    (hL : ∀ x y, ‖gradient E x - gradient E y‖ ≤ L * ‖x - y‖) (x : EuclideanSpace ℝ (Fin m)) :
    E (x - L⁻¹ • gradient E x) ≤ E x - ‖gradient E x‖ ^ 2 / (2 * L) := by
  have h := quad E L hE hL x (-(L⁻¹ • gradient E x))
  rw [← sub_eq_add_neg, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL0)] at h
  have e : -(L⁻¹ * ‖gradient E x‖ ^ 2) + L / 2 * (L⁻¹ * ‖gradient E x‖) ^ 2 =
      -(‖gradient E x‖ ^ 2 / (2 * L)) := by
    field_simp; ring
  linarith

lemma rate (m : ℕ) (E : EuclideanSpace ℝ (Fin m) → ℝ) (L μ Einf : ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (hμ : 0 < μ) (hμL : μ ≤ L) (hE : Differentiable ℝ E)
    (hL : ∀ x y, ‖gradient E x - gradient E y‖ ≤ L * ‖x - y‖) (hinf : ∀ x, Einf ≤ E x)
    (hPL : ∀ x, E x ≤ E x₀ → 2 * μ * (E x - Einf) ≤ ‖gradient E x‖ ^ 2) :
    ∀ t, E (gd E L x₀ t) - Einf ≤ (1 - μ / L) ^ t * (E x₀ - Einf) := by
  have hL0 : 0 < L := hμ.trans_le hμL
  have hq0 : 0 ≤ 1 - μ / L := by rw [sub_nonneg, div_le_one hL0]; exact hμL
  have hq1 : 1 - μ / L ≤ 1 := by have : 0 < μ / L := div_pos hμ hL0; linarith
  have ha0 : 0 ≤ E x₀ - Einf := sub_nonneg.2 (hinf x₀)
  intro t
  induction t with
  | zero => simp [gd]
  | succ t ih =>
    have hs := step E L hL0 hE hL (gd E L x₀ t)
    have hsub : E (gd E L x₀ t) ≤ E x₀ := by
      have : (1 - μ / L) ^ t * (E x₀ - Einf) ≤ E x₀ - Einf :=
        mul_le_of_le_one_left ha0 (pow_le_one₀ hq0 hq1)
      linarith
    have hp := hPL _ hsub
    have h1 : ‖gradient E (gd E L x₀ t)‖ ^ 2 / (2 * L) ≥ μ / L * (E (gd E L x₀ t) - Einf) := by
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_div_iff₀ hL0 (by positivity)]
      nlinarith
    change E (gd E L x₀ t - L⁻¹ • gradient E (gd E L x₀ t)) - Einf ≤ _
    rw [pow_succ]
    have h2 : E (gd E L x₀ t - L⁻¹ • gradient E (gd E L x₀ t)) - Einf ≤
        (1 - μ / L) * (E (gd E L x₀ t) - Einf) := by linarith
    calc _ ≤ (1 - μ / L) * (E (gd E L x₀ t) - Einf) := h2
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ t * (E x₀ - Einf)) := mul_le_mul_of_nonneg_left ih hq0
      _ = _ := by ring

end P181003358

open P181003358 OMA.S_arxiv_1810_03358_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03358_c2.main := by
  intro m E L μ Einf x₀ hμ hμL hE hL hinf hPL
  have hR := rate m E L μ Einf x₀ hμ hμL hE hL hinf hPL
  refine ⟨hR, ?_⟩
  have hL0 : 0 < L := hμ.trans_le hμL
  set q := 1 - μ / L with hq
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, div_le_one hL0]; exact hμL
  have hq1 : q < 1 := by have : 0 < μ / L := div_pos hμ hL0; rw [hq]; linarith
  set a := E x₀ - Einf with ha
  have ha0 : 0 ≤ a := sub_nonneg.2 (hinf x₀)
  set C := √(2 * a / L) with hC
  set r := √q with hr
  have hr1 : r < 1 := by rw [hr, Real.sqrt_lt' one_pos]; simpa using hq1
  have hdist : ∀ t, dist (gd E L x₀ t) (gd E L x₀ (t + 1)) ≤ C * r ^ t := by
    intro t
    have hs := step E L hL0 hE hL (gd E L x₀ t)
    have h1 := hR t
    have h2 := hinf (gd E L x₀ (t + 1))
    change E (gd E L x₀ t - L⁻¹ • gradient E (gd E L x₀ t)) ≤ _ at hs
    have e : dist (gd E L x₀ t) (gd E L x₀ (t + 1)) = L⁻¹ * ‖gradient E (gd E L x₀ t)‖ := by
      rw [dist_eq_norm]
      change ‖gd E L x₀ t - (gd E L x₀ t - L⁻¹ • gradient E (gd E L x₀ t))‖ = _
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL0)]
    rw [e]
    have hg : ‖gradient E (gd E L x₀ t)‖ ^ 2 ≤ 2 * L * (q ^ t * a) := by
      change E (gd E L x₀ (t + 1)) ≤ _ at hs
      have : ‖gradient E (gd E L x₀ t)‖ ^ 2 / (2 * L) ≤ q ^ t * a := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have hsq : (L⁻¹ * ‖gradient E (gd E L x₀ t)‖) ^ 2 ≤ (C * r ^ t) ^ 2 := by
      rw [mul_pow, mul_pow, hC, hr, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm t 2, pow_mul,
        Real.sq_sqrt hq0]
      calc L⁻¹ ^ 2 * ‖gradient E (gd E L x₀ t)‖ ^ 2 ≤ L⁻¹ ^ 2 * (2 * L * (q ^ t * a)) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = 2 * a / L * q ^ t := by field_simp
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  obtain ⟨xs, hxs⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr1 hdist)
  refine ⟨xs, hxs, ?_, fun t => ?_⟩
  · have h1 : Tendsto (fun t => E (gd E L x₀ t)) atTop (𝓝 (E xs)) :=
      (hE.continuous.tendsto xs).comp hxs
    have h2 : Tendsto (fun t => E (gd E L x₀ t)) atTop (𝓝 Einf) := by
      have h3 : Tendsto (fun t : ℕ => Einf + q ^ t * a) atTop (𝓝 Einf) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const a |>.const_add Einf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun t => hinf _)
        (fun t => by have := hR t; simp only at this ⊢; linarith)
    exact tendsto_nhds_unique h1 h2
  · rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto r C hr1 hdist hxs t
