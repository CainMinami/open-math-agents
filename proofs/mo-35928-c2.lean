import OMAStatements.S_mo_35928_c2

open MeasureTheory ProbabilityTheory Set Real OMA.S_mo_35928_c2
open scoped ENNReal

noncomputable section

namespace GammaCoupling

private lemma mean_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ∂gammaMeasure a r) = a / r := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have he : (fun x ↦ (gammaPDF a r x).toReal • x) =
      (Ici (0 : ℝ)).indicator
        (fun x ↦ (r ^ a / Gamma a) * (x ^ (a + 1 - 1) * exp (-(r * x)))) := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    by_cases h : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr h), gammaPDFReal, if_pos h]
      rcases h.eq_or_lt with hx | hx
      · subst x
        rw [add_sub_cancel_right, Real.zero_rpow ha.ne']
        ring
      · rw [show a + 1 - 1 = a - 1 + 1 by ring, Real.rpow_add_one hx.ne']
        ring
    · simp [gammaPDFReal, h]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr,
    Real.Gamma_add_one ha.ne', Real.rpow_add_one (by positivity : (1 / r : ℝ) ≠ 0),
    Real.div_rpow zero_le_one hr.le, Real.one_rpow]
  have hg := (Gamma_pos_of_pos ha).ne'
  have hp := (rpow_pos_of_pos hr a).ne'
  field_simp

private lemma gamma_lower {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc (1 : ℝ) 10, d ≤ gammaPDFReal a r x := by
  let f (x : ℝ) := r ^ a / Gamma a * x ^ (a - 1) * exp (-(r * x))
  have hf : ContinuousOn f (Icc 1 10) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    apply ContinuousAt.continuousWithinAt
    unfold f
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx'.ne'))).mul
      (by fun_prop)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hf
  have he : ∀ y ∈ Icc (1 : ℝ) 10, f y = gammaPDFReal a r y := by
    intro y hy
    exact (if_pos (zero_le_one.trans hy.1)).symm
  refine ⟨f x, ?_, fun y hy ↦ (hmin hy).trans_eq (he y hy)⟩
  rw [he x hx]
  exact gammaPDFReal_pos ha hr (zero_lt_one.trans_le hx.1)

-- 三个单位区间取相同的质量。
private def strip (c u : ℝ) : Measure ℝ :=
  ENNReal.ofReal c • volume.restrict (Ioc u (u + 1))

private lemma mass (c u : ℝ) : strip c u univ = ENNReal.ofReal c := by
  simp [strip, Measure.smul_apply, Real.volume_Ioc]

private instance (c u : ℝ) : IsFiniteMeasure (strip c u) :=
  ⟨by rw [mass]; exact ENNReal.ofReal_lt_top⟩

private lemma strip_mean {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (∫ x, x ∂strip c u) = c * (u + 1/2) := by
  rw [strip, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    ← intervalIntegral.integral_of_le (by linarith : u ≤ u + 1), integral_id]
  ring

private lemma strips_le {a r c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ Icc (1 : ℝ) 10, c + c + c ≤ gammaPDFReal a r x) :
    strip c 1 + strip c 5 + strip c 9 ≤ gammaMeasure a r := by
  let M := volume.restrict (Icc (1 : ℝ) 10)
  let k := ENNReal.ofReal c
  have aux (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 9) : strip c u ≤ k • M := by
    have hs : Ioc u (u+1) ⊆ Icc (1 : ℝ) 10 := by
      rintro x ⟨h₁,h₂⟩
      exact ⟨hu.trans h₁.le, by linarith⟩
    intro t
    simp only [strip, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono hs le_rfl t) k
  refine (add_le_add (add_le_add (aux 1 le_rfl (by norm_num))
    (aux 5 (by norm_num) (by norm_num))) (aux 9 (by norm_num) le_rfl)).trans ?_
  rw [← add_smul, ← add_smul, ← withDensity_const]
  unfold M
  rw [← withDensity_indicator measurableSet_Icc]
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Icc (1 : ℝ) 10
  · rw [indicator_of_mem hx]
    unfold k
    rw [← ENNReal.ofReal_add hc.le hc.le, ← ENNReal.ofReal_add (by positivity) hc.le]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  · rw [indicator_of_notMem hx]
    exact zero_le

private abbrev boxM (c u v : ℝ) := (strip c u).prod (strip c v)
private abbrev diagonal (c : ℝ) := boxM c 1 1 + boxM c 5 5 + boxM c 9 9
private abbrev firstSwap (c : ℝ) := boxM c 1 5 + boxM c 5 1 + boxM c 9 9
private abbrev lastSwap (c : ℝ) := boxM c 1 1 + boxM c 5 9 + boxM c 9 5

private lemma diag_le {c : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    (hμ : strip c 1 + strip c 5 + strip c 9 ≤ μ)
    (hν : strip c 1 + strip c 5 + strip c 9 ≤ ν) :
    diagonal c ≤ μ.prod ν := by
  have h₁ : strip c 1 ≤ ν := by
    intro t
    have h := hν t
    simp only [Measure.add_apply] at h
    exact (le_add_right (le_add_right le_rfl)).trans h
  have h₅ : strip c 5 ≤ ν := by
    intro t
    have h := hν t
    simp only [Measure.add_apply] at h
    exact (le_add_right (le_add_left le_rfl)).trans h
  have h₉ : strip c 9 ≤ ν := by
    intro t
    have h := hν t
    simp only [Measure.add_apply] at h
    exact (le_add_left le_rfl).trans h
  refine le_trans ?_ (Measure.prod_mono hμ (le_refl ν))
  rw [Measure.add_prod, Measure.add_prod]
  exact add_le_add (add_le_add (Measure.prod_mono le_rfl h₁)
    (Measure.prod_mono le_rfl h₅)) (Measure.prod_mono le_rfl h₉)

private abbrev xy (z : ℝ × ℝ) := z.1 * z.2

private lemma box_int {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    Integrable xy (boxM c u v) := by
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun x ↦ x) (strip c t) := by
    apply Integrable.of_integral_ne_zero
    rw [strip_mean hc]
    positivity
  exact (hi u hu).mul_prod (hi v hv)

private lemma box_moment {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    (∫ z, xy z ∂boxM c u v) = c * (u + 1/2) * (c * (v + 1/2)) := by
  rw [boxM, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), strip_mean hc, strip_mean hc]

-- 两次交换都保持边缘，且都使混合矩减少 16 c²。
private def SwapData (c : ℝ) (T : Measure (ℝ × ℝ)) : Prop :=
  T.map Prod.fst = (diagonal c).map Prod.fst ∧
  T.map Prod.snd = (diagonal c).map Prod.snd ∧
  Integrable xy T ∧
  (∫ z, xy z ∂T) = (∫ z, xy z ∂diagonal c) - 16 * c^2

private lemma swaps {c : ℝ} (hc : 0 < c) :
    SwapData c (firstSwap c) ∧ SwapData c (lastSwap c) := by
  have h1 : 0 < (1 : ℝ) := by norm_num
  have h5 : 0 < (5 : ℝ) := by norm_num
  have h9 : 0 < (9 : ℝ) := by norm_num
  have i11 := box_int hc h1 h1
  have i15 := box_int hc h1 h5
  have i51 := box_int hc h5 h1
  have i55 := box_int hc h5 h5
  have i59 := box_int hc h5 h9
  have i95 := box_int hc h9 h5
  have i99 := box_int hc h9 h9
  have d : (∫ z, xy z ∂diagonal c) =
      c * (1 + 1/2) * (c * (1 + 1/2)) + c * (5 + 1/2) * (c * (5 + 1/2)) +
      c * (9 + 1/2) * (c * (9 + 1/2)) := by
    rw [diagonal, integral_add_measure (i11.add_measure i55) i99, integral_add_measure i11 i55,
      box_moment hc, box_moment hc, box_moment hc]
  constructor
  · refine ⟨?_, ?_, (i15.add_measure i51).add_measure i99, ?_⟩
    · simp only [firstSwap, diagonal, boxM, Measure.map_add _ _ measurable_fst,
        Measure.map_fst_prod, mass]
    · simp only [firstSwap, diagonal, boxM, Measure.map_add _ _ measurable_snd,
        Measure.map_snd_prod, mass]
      ac_rfl
    · rw [firstSwap, integral_add_measure (i15.add_measure i51) i99, integral_add_measure i15 i51,
        box_moment hc, box_moment hc, box_moment hc, d]
      ring
  · refine ⟨?_, ?_, (i11.add_measure i59).add_measure i95, ?_⟩
    · simp only [lastSwap, diagonal, boxM, Measure.map_add _ _ measurable_fst,
        Measure.map_fst_prod, mass]
    · simp only [lastSwap, diagonal, boxM, Measure.map_add _ _ measurable_snd,
        Measure.map_snd_prod, mass]
      ac_rfl
    · rw [lastSwap, integral_add_measure (i11.add_measure i59) i95, integral_add_measure i11 i59,
        box_moment hc, box_moment hc, box_moment hc, d]
      ring

private def tail : Set (ℝ × ℝ) := OMA.S_mo_35928_c2.harmonic ⁻¹' Ioi 4

private lemma on_box (c u v : ℝ) :
    ∀ᵐ z ∂boxM c u v, z.1 ∈ Ioc u (u+1) ∧ z.2 ∈ Ioc v (v+1) := by
  rw [boxM, strip, strip, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict]
  exact Measure.ae_smul_measure (Measure.ae_smul_measure
    (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)) _) _

private lemma tail_zero (c : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u = 1 ∨ v = 1) : boxM c u v tail = 0 := by
  rw [← measure_empty (μ := boxM c u v)]
  apply measure_congr
  filter_upwards [on_box c u v] with z hz
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
  have xp := hu.trans hx
  have yp := hv.trans hy
  have hl : OMA.S_mo_35928_c2.harmonic z ≤ 4 := by
    apply (div_le_iff₀ (add_pos xp yp)).mpr
    rcases h with rfl | rfl
    · nlinarith [mul_le_mul_of_nonneg_right hx' yp.le]
    · nlinarith [mul_le_mul_of_nonneg_left hy' xp.le]
  change (4 < OMA.S_mo_35928_c2.harmonic z) = False
  exact eq_false (not_lt.mpr hl)

private lemma tail_full (c : ℝ) {u v : ℝ} (hu : 5 ≤ u) (hv : 5 ≤ v) :
    boxM c u v tail = ENNReal.ofReal c * ENNReal.ofReal c := by
  have he : boxM c u v tail = boxM c u v univ := by
    apply measure_congr
    filter_upwards [on_box c u v] with z hz
    have hx := hu.trans_lt hz.1.1
    have hy := hv.trans_lt hz.2.1
    have hl : 4 < OMA.S_mo_35928_c2.harmonic z := by
      apply (lt_div_iff₀ (by linarith : 0 < z.1 + z.2)).mpr
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
    change (4 < OMA.S_mo_35928_c2.harmonic z) = True
    exact eq_true hl
  rw [he, boxM, ← univ_prod_univ, Measure.prod_prod, mass, mass]

-- 在第一种配对中恰有一个方块落在调和平均大于 4 的区域，第二种有两个。
private lemma distinct_laws {c : ℝ} (hc : 0 < c) (R : Measure (ℝ × ℝ))
    [IsFiniteMeasure R] :
    (R + firstSwap c).map OMA.S_mo_35928_c2.harmonic ≠
      (R + lastSwap c).map OMA.S_mo_35928_c2.harmonic := by
  have hm : Measurable OMA.S_mo_35928_c2.harmonic := by
    unfold OMA.S_mo_35928_c2.harmonic
    fun_prop
  have h1 : 0 < (1 : ℝ) := by norm_num
  have h5 : 0 < (5 : ℝ) := by norm_num
  have h9 : (5 : ℝ) ≤ 9 := by norm_num
  intro h
  have he := congrArg (fun μ : Measure ℝ ↦ μ (Ioi 4)) h
  rw [Measure.map_apply hm measurableSet_Ioi, Measure.map_apply hm measurableSet_Ioi] at he
  change (R + firstSwap c) tail = (R + lastSwap c) tail at he
  rw [Measure.add_apply R (firstSwap c), Measure.add_apply R (lastSwap c),
    ENNReal.add_right_inj (measure_ne_top R tail)] at he
  simp only [firstSwap, lastSwap, Measure.add_apply,
    tail_zero c h1 h5 (Or.inl rfl), tail_zero c h5 h1 (Or.inr rfl),
    tail_zero c h1 h1 (Or.inl rfl), tail_full c h9 h9,
    tail_full c le_rfl h9, tail_full c h9 le_rfl, zero_add] at he
  have hf : ENNReal.ofReal c * ENNReal.ofReal c ≠ ∞ := by finiteness
  have hp : 0 < ENNReal.ofReal c * ENNReal.ofReal c := by positivity
  exact hp.ne ((ENNReal.add_right_inj hf).mp ((add_zero _).trans he))

private lemma data_of_swap {a r b s c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hs : 0 < s) {R T : Measure (ℝ × ℝ)}
    (hR : R + diagonal c = (gammaMeasure a r).prod (gammaMeasure b s))
    (ht : SwapData c T) :
    HasData a r b s (-(16 * c^2) / ((√a / r) * (√b / s))) (R + T) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_gammaMeasure hb hs
  obtain ⟨hfst, hsnd, hi, hdiff⟩ := ht
  have hf : (R + T).map Prod.fst = gammaMeasure a r := by
    rw [Measure.map_add _ _ measurable_fst, hfst, ← Measure.map_add _ _ measurable_fst,
      hR, Measure.map_fst_prod, measure_univ, one_smul]
  have hg : (R + T).map Prod.snd = gammaMeasure b s := by
    rw [Measure.map_add _ _ measurable_snd, hsnd, ← Measure.map_add _ _ measurable_snd,
      hR, Measure.map_snd_prod, measure_univ, one_smul]
  have hprod : (∫ z, xy z ∂(R + diagonal c)) = (a / r) * (b / s) := by
    rw [hR, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      mean_gamma ha hr, mean_gamma hb hs]
  have hi' : Integrable xy (R + diagonal c) :=
    Integrable.of_integral_ne_zero (by rw [hprod]; positivity)
  have hri : Integrable xy R := hi'.mono_measure (by
    intro t
    rw [Measure.add_apply]
    exact le_add_right le_rfl)
  have hdi : Integrable xy (diagonal c) := hi'.mono_measure (by
    intro t
    rw [Measure.add_apply]
    exact le_add_left le_rfl)
  refine ⟨⟨?_⟩, hf, hg, hri.add_measure hi, ?_⟩
  · have hu := congrArg (fun μ : Measure ℝ ↦ μ univ) hf
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using hu
  · rw [integral_add_measure hri hdi] at hprod
    rw [integral_add_measure hri hi, hdiff, ← hprod]
    ring

end GammaCoupling

open GammaCoupling

theorem OMA.solution : type_of% @OMA.S_mo_35928_c2.main := by
  intro a r b s ha hr hb hs _ _
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_gammaMeasure hb hs
  obtain ⟨p,hp,hp'⟩ := gamma_lower ha hr
  obtain ⟨q,hq,hq'⟩ := gamma_lower hb hs
  let c := min p q / 3
  have hc : 0 < c := by unfold c; positivity
  have hpc : c + c + c ≤ p := by unfold c; linarith [min_le_left p q]
  have hqc : c + c + c ≤ q := by unfold c; linarith [min_le_right p q]
  have hd : diagonal c ≤ (gammaMeasure a r).prod (gammaMeasure b s) :=
    diag_le (strips_le hc fun x hx ↦ hpc.trans (hp' x hx))
      (strips_le hc fun x hx ↦ hqc.trans (hq' x hx))
  let R := (gammaMeasure a r).prod (gammaMeasure b s) - diagonal c
  have hR : R + diagonal c = (gammaMeasure a r).prod (gammaMeasure b s) :=
    Measure.sub_add_cancel_of_le hd
  obtain ⟨ht,hu⟩ := swaps hc
  refine ⟨-(16 * c^2) / ((√a / r) * (√b / s)), ?_, R + firstSwap c, R + lastSwap c,
    data_of_swap ha hr hb hs hR ht, data_of_swap ha hr hb hs hR hu,
    distinct_laws hc R⟩
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

end

