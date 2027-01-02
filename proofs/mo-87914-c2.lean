import OMAStatements.S_mo_87914_c2

open MeasureTheory Filter Topology Set
open OMA.S_mo_87914_c2

namespace HilbertObstruction

variable {R : ℝ} {g : ℝ → ℝ}

private lemma integrable_weight (hg : LocallyIntegrable g volume)
    (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (-R) R)) :
    Integrable (fun y => w y * g y) := by
  have hi := (hg.integrableOn_isCompact isCompact_Icc).continuousOn_mul hw isCompact_Icc
  apply ((integrable_indicator_iff measurableSet_Icc).mpr hi).congr
  filter_upwards [hs] with y hy
  by_cases h : y ∈ Icc (-R) R
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hy (lt_of_not_ge fun h' => h (abs_le.mp h')), mul_zero]

-- An L¹ error bounded by an arbitrarily small multiple of a fixed majorant.
private lemma zero_by_approx {u : ℝ → ℝ} (hu : Integrable u) (hg : Integrable g)
    (h : ∀ δ : ℝ, 0 < δ → ∃ v : ℝ → ℝ, Integrable v ∧ (∫ y, v y) = 0 ∧
      ∀ᵐ y ∂volume, ‖u y - v y‖ ≤ δ * ‖g y‖) :
    (∫ y, u y) = 0 := by
  by_contra he
  let M := ∫ y, ‖g y‖
  have hm : 0 < M + 1 := by
    have : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    linarith
  let δ := ‖∫ y, u y‖ / (M + 1)
  have hd : 0 < δ := div_pos (norm_pos_iff.mpr he) hm
  obtain ⟨v, hv, hz, hb⟩ := h δ hd
  have hle := norm_integral_le_of_norm_le (hg.norm.const_mul δ) hb
  rw [integral_sub hu hv, hz, sub_zero, integral_const_mul] at hle
  have hd' : δ * (M + 1) = ‖∫ y, u y‖ := div_mul_cancel₀ _ hm.ne'
  change ‖∫ y, u y‖ ≤ δ * M at hle
  nlinarith

private lemma kernel_int (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0) {x : ℝ} (hx : R < x) :
    Integrable (fun y => g y / (x - y)) := by
  have hc : ContinuousOn (fun y => (x - y)⁻¹) (Icc (-R) R) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun y hy =>
      (sub_pos.mpr (lt_of_le_of_lt hy.2 hx)).ne'
  simpa only [div_eq_mul_inv, mul_comm] using integrable_weight hg.locallyIntegrable hs hc

-- For arbitrarily large x the weight x/(x-y) is uniformly close to 1 on the support.
private lemma zero_mass (hR : 0 < R) (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0)
    (ht : ∀ᵐ x ∂volume, R < x → (∫ y, g y / (x - y)) = 0) :
    (∫ y, g y) = 0 := by
  apply zero_by_approx hg hg
  intro δ hd
  obtain ⟨x, hx, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Ioi (R + R / δ)).Nonempty from nonempty_Ioi)).ne' (ae_restrict_of_ae ht)
  change R + R / δ < x at hx
  have hxr : R < x := by linarith [div_pos hR hd]
  refine ⟨fun y => x * (g y / (x - y)), (kernel_int hg hs hxr).const_mul x,
    by rw [integral_const_mul, ht' hxr, mul_zero], ?_⟩
  filter_upwards [hs] with y hy
  by_cases h : R < |y|
  · simp [hy h]
  have hyR := le_of_not_gt h
  have hyx : 0 < x - y := by linarith [le_abs_self y]
  have hr : |y| / (x - y) ≤ δ := by
    rw [div_le_iff₀ hyx]
    have hd' := (div_lt_iff₀ hd).mp (show R / δ < x - R by linarith)
    nlinarith [le_abs_self y]
  rw [show g y - x * (g y / (x - y)) = -(y / (x - y)) * g y by
        field_simp
        ring, norm_mul, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

-- The resolvent identity passes the same exterior vanishing condition to y*g(y).
private lemma moments (hR : 0 < R) (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0)
    (ht : ∀ᵐ x ∂volume, R < x → (∫ y, g y / (x - y)) = 0) (n : ℕ) :
    (∫ y, y ^ n * g y) = 0 := by
  induction n generalizing g with
  | zero => simpa using zero_mass hR hg hs ht
  | succ n ih =>
    have hi : Integrable (fun y => y * g y) :=
      integrable_weight hg.locallyIntegrable hs continuousOn_id
    have hs' : ∀ᵐ y ∂volume, R < |y| → y * g y = 0 := by
      filter_upwards [hs] with y hy h using by rw [hy h, mul_zero]
    simp_rw [pow_succ, mul_assoc]
    apply ih hi hs'
    filter_upwards [ht] with x hx hxr
    calc
      _ = ∫ y, x * (g y / (x - y)) - g y := by
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        by_cases h : R < |y|
        · simp [hy h]
        have hxy : 0 < x - y := by linarith [le_abs_self y]
        field_simp
        ring
      _ = 0 := by
        rw [integral_sub ((kernel_int hg hs hxr).const_mul x) hg, integral_const_mul,
          hx hxr, zero_mass hR hg hs ht, mul_zero, sub_zero]

private lemma zero_of_moments (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0)
    (hm : ∀ n : ℕ, (∫ y, y ^ n * g y) = 0) :
    ∀ᵐ y ∂volume, g y = 0 := by
  have hi (p : Polynomial ℝ) : Integrable (fun y => p.eval y * g y) :=
    integrable_weight hg.locallyIntegrable hs p.continuous.continuousOn
  have hp (p : Polynomial ℝ) : (∫ y, p.eval y * g y) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add (hi p) (hi q), ip, iq, add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      rw [integral_const_mul, hm n, mul_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
  intro φ hφ _
  change (∫ y, φ y * g y) = 0
  apply zero_by_approx (integrable_weight hg.locallyIntegrable hs hφ.continuous.continuousOn) hg
  intro δ hd
  obtain ⟨p, hp'⟩ := exists_polynomial_near_of_continuousOn (-R) R φ
    hφ.continuous.continuousOn δ hd
  refine ⟨_, hi p, hp p, ?_⟩
  filter_upwards [hs] with y hy
  by_cases h : R < |y|
  · simp [hy h]
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hp' y (abs_le.mp (le_of_not_gt h))).le (norm_nonneg _)

private lemma exterior_limit (hs : ∀ᵐ y ∂volume, R < |y| → g y = 0)
    {x : ℝ} (hx : R < x) :
    Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε ≤ |x - y|}, g y / (x - y))
      (𝓝[>] 0) (𝓝 (∫ y, g y / (x - y))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr hx))] with ε hε
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hs] with y hy h
  change ¬ ε ≤ |x - y| at h
  change ε < x - R at hε
  rw [hy (by linarith [le_abs_self (x-y), le_abs_self y]), zero_div]

private lemma compact_iff {f : ℝ → ℝ} (hR : 0 < R)
    (hf : ∀ᵐ x ∂volume, R < |x| → f x = 0) :
    Solvable f ↔ ∀ᵐ x ∂volume, f x = 0 := by
  constructor
  · rintro ⟨g, _, hg, he⟩
    have hs : ∀ᵐ y ∂volume, R < |y| → g y = 0 := by
      filter_upwards [hf, he] with y hy ey h
      obtain ⟨t, _, et⟩ := ey
      exact sq_eq_zero_iff.mp (by nlinarith [hy h, sq_nonneg t])
    have ht : ∀ᵐ x ∂volume, R < x → (∫ y, g y / (x - y)) = 0 := by
      filter_upwards [hf, he] with x hx ex h
      obtain ⟨t, ht, et⟩ := ex
      have hz : t = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [hx (lt_of_lt_of_le h (le_abs_self x)), sq_nonneg (g x)]
      rw [hz, mul_zero] at ht
      exact tendsto_nhds_unique (exterior_limit hs h) ht
    have hi : Integrable g := by
      simpa using integrable_weight (hg.locallyIntegrable (by norm_num)) hs
        (continuousOn_const (c := (1 : ℝ)))
    have hz := zero_of_moments hi hs (moments hR hi hs ht)
    filter_upwards [hz, he] with x hx ex
    obtain ⟨t, ht, et⟩ := ex
    have hv (ε : ℝ) : (∫ y in {y : ℝ | ε ≤ |x - y|}, g y / (x - y)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae hz] with y hy using by simp [hy]
    simp_rw [hv] at ht
    have h0 : Real.pi * t = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    simpa [hx, (mul_eq_zero.mp h0).resolve_left Real.pi_ne_zero] using et
  · intro hz
    refine ⟨fun _ => 0, fun _ => rfl, MemLp.zero', ?_⟩
    filter_upwards [hz] with x hx
    exact ⟨0, by simp, by simp [hx]⟩

end HilbertObstruction

open HilbertObstruction

theorem OMA.solution : type_of% @OMA.S_mo_87914_c2.main := by
  constructor
  · intro hall
    let f := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    have he : Function.Even f := by
      intro x
      simp only [f, indicator, mem_Icc, ← abs_le, abs_neg]
    have hi : Integrable f := (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; finiteness))
    have hn : ∀ x, 0 ≤ f x := by
      intro x
      simp only [f, indicator]
      split <;> norm_num
    have hs : ∀ᵐ x ∂volume, 1 < |x| → f x = 0 := by
      filter_upwards with x hx
      have hout : x ∉ Icc (-1 : ℝ) 1 := fun h => hx.not_ge (abs_le.mpr h)
      exact indicator_of_notMem hout (fun _ : ℝ => (1 : ℝ))
    have hz := (compact_iff zero_lt_one hs).mp (hall f he hi hn)
    obtain ⟨x, hx, hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Icc (-1 : ℝ) 1) ≠ 0 by rw [Real.volume_Icc]; norm_num)
      (ae_restrict_of_ae hz)
    simp [f, hx] at hx'
  · rintro f _ _ ⟨R, hR, hf⟩
    exact compact_iff hR hf
