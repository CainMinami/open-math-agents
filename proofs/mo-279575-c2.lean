import OMAStatements.S_mo_279575_c2

open Complex Set Filter Topology OMA.S_mo_279575_c2
noncomputable section
namespace DigammaProof

private def K (n : ℕ) (z : ℂ) := ((n : ℂ) + 3)⁻¹ * ((n : ℂ) + 2 + z)⁻¹

private lemma major : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))

private lemma denom (n : ℕ) {z : ℂ} (hz : -1 < z.re) :
    (n : ℝ) + 1 ≤ ‖(n : ℂ) + 2 + z‖ := by
  apply le_trans _ (re_le_norm _)
  simp
  linarith

private lemma bound (n : ℕ) (z : ℂ) (hz : -1 < z.re) :
    ‖K n z‖ ≤ 1 / ((n : ℝ) + 1)^2 := by
  rw [K, norm_mul, norm_inv, norm_inv, ← mul_inv, one_div, sq]
  apply inv_anti₀ (by positivity)
  · apply mul_le_mul _ (denom n hz) (by positivity) (norm_nonneg _)
    apply le_trans _ (re_le_norm _)
    norm_num

private lemma sm {z : ℂ} (hz : -1 < z.re) : Summable (fun n => K n z) :=
  major.of_norm_bounded fun n => bound n z hz

private def R (z : ℂ) := -(Real.eulerMascheroniConstant : ℂ) + 1 +
    (1/2 - (z+1)⁻¹) + (z - 1) * ∑' n : ℕ, K n z

private lemma reg {z : ℂ} (hz : -1 < z.re) : AnalyticAt ℂ R z := by
  have ho : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re
  have ht : DifferentiableOn ℂ (fun w => ∑' n, K n w) {w : ℂ | -1 < w.re} := by
    refine differentiableOn_tsum_of_summable_norm (F := K) major ?_ ho bound
    intro n w hw
    have hne : (n : ℂ) + 2 + w ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denom n hw))
    unfold K
    fun_prop (disch := assumption)
  have hne : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have ha := ht.analyticAt (ho.mem_nhds hz)
  unfold R
  exact (analyticAt_const.add (analyticAt_const.sub ((analyticAt_id.add analyticAt_const).inv hne))).add
    ((analyticAt_id.sub analyticAt_const).mul ha)

private lemma formula (z : ℂ) : psi z = R z - z⁻¹ := by
  unfold psi R K
  ring

private lemma upper {z : ℂ} (hz : -1 < z.re) (hi : 0 < z.im) : 0 < (psi z).im := by
  have hs := (sm hz).mul_left (z-1)
  have ht : 0 ≤ ((z-1) * ∑' n, K n z).im := by
    rw [← tsum_mul_left, im_tsum hs]
    apply tsum_nonneg
    intro n
    have h1 : (n : ℂ) + 3 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (n : ℂ) + 2 + z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denom n hz))
    have e : (z-1) * K n z = ((n : ℂ) + 3)⁻¹ - ((n : ℂ) + 2 + z)⁻¹ := by
      unfold K
      field_simp
      ring
    rw [e]
    norm_num [inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi.le) (normSq_nonneg _)
  have hn : z ≠ 0 := by intro h; simp [h] at hi
  have hp := div_pos hi (normSq_pos.mpr hn)
  have hq := div_nonneg hi.le (normSq_nonneg (z+1))
  change 0 < (-(Real.eulerMascheroniConstant : ℂ) + (1 - z⁻¹) + (1/2 - (z+1)⁻¹) +
    (z - 1) * ∑' n, K n z).im
  norm_num [inv_im, neg_div] at ht ⊢
  linarith

private lemma analytic {z : ℂ} (hz : -1 < z.re) (hn : z ≠ 0) : AnalyticAt ℂ psi z := by
  rw [show psi = fun w => R w - w⁻¹ from funext formula]
  exact (reg hz).sub (analyticAt_id.inv hn)

private lemma realPsi (x : ℝ) : ((psi x).re : ℂ) = psi x := by
  have h : (psi x).im = 0 := by
    apply conj_eq_iff_im.mp
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
    have h3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ _
    simp [psi, conj_tsum, h2, h3]
  exact Complex.ext rfl (by simp [h])

private lemma negative (a : ℝ) :
    ∃ x : ℝ, -1 < x ∧ x < 0 ∧ a < (psi x).re := by
  have hr : Tendsto (fun x : ℝ => (R x).re) (𝓝[<] 0) (𝓝 (R 0).re) := by
    have h := (reg (z := 0) (by simp)).continuousAt
    exact (continuous_re.continuousAt.comp (h.comp_of_eq
      (show ContinuousAt (fun x : ℝ => (x : ℂ)) 0 from continuous_ofReal.continuousAt)
      (by simp))).continuousWithinAt
  have hi : Tendsto (fun x : ℝ => -x⁻¹) (𝓝[<] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero
  have ht := (hr.add_atTop hi).eventually (eventually_gt_atTop a)
  have hl : ∀ᶠ x : ℝ in 𝓝[<] 0, -1 < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨x, hx, hx0, hx1⟩ := (hl.and ((show ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 from self_mem_nhdsWithin).and ht)).exists
  exact ⟨x, hx, hx0, by simpa [formula, ← ofReal_inv, sub_eq_add_neg] using hx1⟩

private def D (a : ℝ) := {z : ℂ | -1 < z.re ∧ z ≠ 0 ∧ 0 ≤ z.im ∧
    ((psi z).im ≠ 0 ∨ a < (psi z).re)}

private lemma conn (a : ℝ) : IsPreconnected (D a) := by
  have hc : Convex ℝ {z : ℂ | -1 < z.re ∧ 0 < z.im} :=
    (convex_halfSpace_gt reCLM.isLinear (-1)).inter (convex_halfSpace_gt imCLM.isLinear 0)
  apply hc.isPreconnected.subset_closure
  · rintro z ⟨hz, hi⟩
    exact ⟨hz, by intro h; simp [h] at hi, hi.le, Or.inl (upper hz hi).ne'⟩
  rintro z ⟨hz, _, hi, _⟩
  have ht : Tendsto (fun t : ℝ => z + t * I) (𝓝[>] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt, Pi.add_def, Pi.mul_def] using ((continuous_const (y := z)).add
      (continuous_ofReal.mul (continuous_const (y := I)))).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  simp [hz, add_pos_of_nonneg_of_pos hi ht']

end DigammaProof
open DigammaProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279575_c2.main) := by
  rintro ⟨a, F, hf, _, hright, hleft⟩
  have ho : IsOpen {z : ℂ | z.im ≠ 0 ∨ a < z.re} :=
    (isOpen_ne_fun continuous_im continuous_const).union (isOpen_lt continuous_const continuous_re)
  have ha : AnalyticOnNhd ℂ (F ∘ psi) (D a) := by
    rintro z ⟨hz, hn, _, hd⟩
    exact (hf.analyticAt (ho.mem_nhds hd)).comp (analytic hz hn)
  obtain ⟨x, hx, he, _⟩ := hright (a+1) (by linarith)
  have hx' : -1 < (x : ℂ).re := by simp; linarith
  have hn : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hy : a < (psi x).re := by rw [he, ofReal_re]; linarith
  have hd : (x : ℂ) ∈ D a := ⟨hx', hn, by simp, Or.inr hy⟩
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), (F ∘ psi) z = id z := by
    have hc : ContinuousAt (fun t : ℝ => (psi t).re) x :=
      continuous_re.continuousAt.comp ((analytic hx' hn).continuousAt.comp continuous_ofReal.continuousAt)
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds (hc (Ioi_mem_nhds hy))] with t ht0 ht1
    exact hleft t ht0 ht1
  have eq := ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id (conn a) hd hfreq
  obtain ⟨u, hu, hu0, hu1⟩ := negative a
  have huD : (u : ℂ) ∈ D a := ⟨hu, ofReal_ne_zero.mpr hu0.ne, by simp, Or.inr hu1⟩
  obtain ⟨v, hv, _, hvu⟩ := hright _ hu1
  rw [realPsi] at hvu
  have huv : u = v := ofReal_injective ((eq huD).symm.trans hvu)
  linarith
