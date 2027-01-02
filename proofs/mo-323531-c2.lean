import OMAStatements.S_mo_323531_c2
open Set Filter MeasureTheory OMA.S_mo_323531_c2
open scoped ENNReal NNReal Topology

private theorem chord (c : Curve ℂ) (hc : curveLength c < ⊤) :
    edist (extendCurve c 1) (extendCurve c 0) ≤ arcLengthMeasure c hc (Ioc 0 1) := by
  have hv : eVariationOn (extendCurve c) (Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hc.ne (eVariationOn.mono _ (subset_univ _))
  unfold arcLengthMeasure
  rw [StieltjesFunction.measure_Ioc]
  change _ ≤ ENNReal.ofReal (variationOnFromTo (extendCurve c) univ 0 1 -
    variationOnFromTo (extendCurve c) univ 0 0)
  rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one,
      univ_inter, ENNReal.ofReal_toReal hv]
  exact eVariationOn.edist_le _ (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)

private theorem finite_base (l h : ℝ) (hh : 0 < h) :
    curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h)) < ⊤ := by
  let S := Icc 0 l ×ˢ Icc 0 h
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let d := (ENNReal.ofReal h)⁻¹
  have hp : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  let ρ := S.indicator (fun _ => d)
  have hr : Measurable ρ := measurable_const.indicator hs
  have ha : ∀ c ∈ imageFamily (rectInclusion l h) (verticalFamily l h),
      ∀ hc : curveLength c < ⊤, 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
        ρ ((extendCurve c t).re, (extendCurve c t).im) ∂arcLengthMeasure c hc := by
    rintro _ ⟨p, hpath, rfl⟩ hc
    let c := (rectInclusion l h).comp p
    have he (t : ℝ) : ρ ((extendCurve c t).re, (extendCurve c t).im) = d :=
      indicator_of_mem (show ((extendCurve c t).re, (extendCurve c t).im) ∈ S from
        (p (projIcc 0 1 zero_le_one t)).property) _
    have h1 : (extendCurve c 1).im = h := by
      change (p (projIcc 0 1 zero_le_one 1) : ℂ).im = h
      convert hpath.2 using 3
      simp
    have h0 : (extendCurve c 0).im = 0 := by
      change (p (projIcc 0 1 zero_le_one 0) : ℂ).im = 0
      convert hpath.1 using 3
      simp
    have hd : ENNReal.ofReal h ≤ edist (extendCurve c 1) (extendCurve c 0) := by
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa [Complex.sub_im, h1, h0, abs_of_pos hh] using
        Complex.abs_im_le_norm (extendCurve c 1 - extendCurve c 0)
    change 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ ((extendCurve c t).re, (extendCurve c t).im)
      ∂arcLengthMeasure c hc
    simp_rw [he]
    rw [setLIntegral_const]
    exact (ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top).ge.trans
      (mul_le_mul_right (hd.trans (chord c hc)) d)
  unfold curveModulus
  refine lt_of_le_of_lt (iInf_le_of_le ρ (iInf_le_of_le hr (iInf_le _ ha))) ?_
  have eq : (fun z => ρ z ^ 2) = S.indicator (fun _ => d ^ 2) := by
    funext z
    by_cases hz : z ∈ S <;> simp [ρ, hz]
  rw [eq, lintegral_indicator hs, setLIntegral_const]
  have hd : d ≠ ⊤ := ENNReal.inv_ne_top.mpr hp
  apply ENNReal.mul_lt_top (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hd))
  unfold planarArea S
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

private theorem widen {Γ : ℕ → Set (Curve ℂ)} {L U : ℕ → ℝ≥0}
    (H : ∀ i, lengthBounds (Γ i) (L i) (U i)) {i n : ℕ} (hi : i ≤ n) :
    lengthBounds (Γ i) (lower L n) (upper U n) := by
  have hi' : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  refine ⟨(Finset.lt_inf'_iff _).mpr (fun j _ => (H j).1), ?_, ?_⟩
  · exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le L hi')).trans (H i).2.1
  · exact (H i).2.2.trans (ENNReal.coe_le_coe.mpr (Finset.le_sup' U hi'))

theorem OMA.solution : type_of% @OMA.S_mo_323531_c2.main := by
  intro l h _ hh f Lv Uv Lh Uh hf b hb
  obtain ⟨hq, hk, ht, hbds⟩ := hf
  let V := verticalFamily l h
  let m := curveModulus (imageFamily (rectInclusion l h) V)
  let M (i : ℕ) := curveModulus (imageFamily (f i) V)
  have bound (i : ℕ) : ∃ K : ℝ≥0, M i ≤ (K : ℝ≥0∞) * m := by
    obtain ⟨K, hK⟩ := (hq i).2
    exact ⟨K, (hK.2 V).2⟩
  have fin (i : ℕ) : M i ≠ ⊤ := by
    obtain ⟨K, hK⟩ := bound i
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (finite_base l h hh).ne) hK
  have pos : 0 < m := by
    obtain ⟨i, hi⟩ := (ht.eventually (eventually_gt_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).exists
    obtain ⟨K, hK⟩ := bound i
    exact pos_of_mul_pos_right (lt_of_lt_of_le hi hK) zero_le
  let P (n i : ℕ) := (b n : ℝ≥0∞) * M i < m
  have good (i : ℕ) : ∀ᶠ n in atTop, P n i := by
    have ht' := ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.mpr hb) (Or.inr (fin i))
    rw [ENNReal.coe_zero, zero_mul] at ht'
    exact ht'.eventually (eventually_lt_nhds pos)
  classical
  let r (n : ℕ) := Nat.findGreatest (P n) n
  have small (n : ℕ) : r n ≤ n := Nat.findGreatest_le n
  have grow : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop i, good i] with n hn hg
    exact Nat.le_findGreatest hn hg
  refine ⟨fun n => f (r n), ⟨fun n => hq (r n), hk.comp grow, ht.comp grow, ?_⟩, ?_⟩
  · intro n
    exact ⟨widen (Γ := fun i => imageFamily (f i) (verticalFamily l h))
            (fun i => (hbds i).1) (small n),
           widen (Γ := fun i => imageFamily (f i) (horizontalFamily l h))
            (fun i => (hbds i).2) (small n)⟩
  · filter_upwards [good 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
