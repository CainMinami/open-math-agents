import OMAStatements.S_mo_265318_c2
import Mathlib

namespace W265318
open MeasureTheory Pointwise OMA.S_mo_265318_c2

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

lemma zero_mem {κ : ℝ} (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hκ : 1 ≤ κ) (hs : -Ω ⊆ κ • Ω) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨u, hu, hu'⟩ := Set.mem_smul_set.1 (hs (Set.neg_mem_neg.2 hw))
  have h := hc hw hu (a := 1 / (κ + 1)) (b := κ / (κ + 1)) (by positivity) (by positivity)
    (by field_simp; ring)
  convert h using 1
  have : κ / (κ + 1) = (1 / (κ + 1)) * κ := by ring
  rw [this, mul_smul, hu', smul_neg, add_neg_cancel]

lemma smul_sub_smul (hc : Convex ℝ Ω) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : s • Ω ⊆ t • Ω := by
  rintro _ ⟨w, hw, rfl⟩
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨0, h0, by simp⟩
  have ht : 0 < t := by linarith
  refine ⟨(s / t) • w, ?_, ?_⟩
  · exact hc.smul_mem_of_zero_mem h0 hw ⟨by positivity, by rw [div_le_one ht]; exact hst⟩
  · simp only [smul_smul]; congr 1; field_simp

lemma vol_smul {s : ℝ} (hs : 0 ≤ s) : volume.real (s • Ω) = s ^ n * volume.real Ω := by
  simp only [Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul, finrank_euclideanSpace_fin]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)]

lemma low {κ : ℝ} (hc : Convex ℝ Ω) (hk : IsCompact Ω) (hi : (interior Ω).Nonempty)
    (hκ : 1 ≤ κ) (hs : -Ω ⊆ κ • Ω) {s t : ℝ} (h0s : 0 ≤ s) (hst : s ≤ t) (h2 : s * κ ≤ 2 - t) :
    s ^ n ≤ a Ω t := by
  have h0 := zero_mem hc (hi.mono interior_subset) hκ hs
  have hpos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hi).ne' hk.measure_lt_top.ne
  rw [a, le_div_iff₀ hpos, ← vol_smul h0s]
  refine measureReal_mono ?_ ?_
  · refine Set.subset_inter (smul_sub_smul hc h0 h0s hst) ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hu'⟩ := Set.mem_smul_set.1 (hs (Set.neg_mem_neg.2 hw))
    obtain ⟨v, hv, hv'⟩ := smul_sub_smul hc h0 (by positivity) h2 ⟨u, hu, rfl⟩
    refine ⟨v, hv, ?_⟩
    simp only [neg_smul] at hv' ⊢
    rw [hv', mul_smul, hu', smul_neg, neg_neg]
  · exact ((hk.smul t).measure_lt_top.trans_le' (measure_mono Set.inter_subset_left)).ne

lemma integ (hk : IsCompact Ω) : IntervalIntegrable (a Ω) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    ((fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, p.1 • p.2)) '' (Set.Icc 0 1 ×ˢ Ω)) ∩
    ((fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, (-(2 - p.1)) • p.2)) '' (Set.Icc 0 1 ×ˢ Ω))
  have hK : MeasurableSet K :=
    (((isCompact_Icc.prod hk).image (by fun_prop)).isClosed.inter
      ((isCompact_Icc.prod hk).image (by fun_prop)).isClosed).measurableSet
  have hm := (measurable_measure_prodMk_left (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hK).ennreal_toReal.div_const (volume.real Ω)
  have he : Set.EqOn (fun t => (volume (Prod.mk t ⁻¹' K)).toReal / volume.real Ω) (a Ω)
      (Set.Icc 0 1) := by
    intro t ht
    have : Prod.mk t ⁻¹' K = (t • Ω) ∩ ((-(2 - t)) • Ω) := by
      ext x
      simp only [K, Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Set.mem_prod, Prod.mk.injEq,
        Prod.exists, Set.mem_smul_set]
      constructor
      · rintro ⟨⟨s, w, ⟨_, hw⟩, rfl, h⟩, ⟨s', w', ⟨_, hw'⟩, rfl, h'⟩⟩
        exact ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩
      · rintro ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩
        exact ⟨⟨t, w, ⟨ht, hw⟩, rfl, h⟩, ⟨t, w', ⟨ht, hw'⟩, rfl, h'⟩⟩
    simp only [this]; rfl
  refine IntegrableOn.congr_fun ?_ he measurableSet_Icc
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [show (volume (Prod.mk t ⁻¹' K)).toReal / volume.real Ω = a Ω t from he ht,
    Real.norm_of_nonneg (by unfold a; positivity)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc _ ≤ volume.real (t • Ω) :=
        measureReal_mono Set.inter_subset_left (hk.smul t).measure_lt_top.ne
    _ = t ^ n * volume.real Ω := vol_smul ht.1
    _ ≤ 1 * volume.real Ω := by gcongr; exact pow_le_one₀ ht.1 ht.2
    _ = _ := one_mul _

lemma part1 {κ : ℝ} (hc : Convex ℝ Ω) (hk : IsCompact Ω) (hi : (interior Ω).Nonempty)
    (hκ : 1 ≤ κ) (hs : -Ω ⊆ κ • Ω) :
    (2 ^ (n + 1) / (κ + 1) ^ n - 1 / κ ^ n) / (n + 1) ≤ ∫ t in (0 : ℝ)..1, a Ω t := by
  have hκ0 : 0 < κ := by linarith
  set c : ℝ := 2 / (κ + 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by linarith)]; linarith
  have hck : c * κ = 2 - c := by rw [hcdef]; field_simp; ring
  have hI := integ hk
  have hI1 : IntervalIntegrable (a Ω) volume 0 c := hI.mono_set (by
    rw [Set.uIcc_of_le hc0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hc1)
  have hI2 : IntervalIntegrable (a Ω) volume c 1 := hI.mono_set (by
    rw [Set.uIcc_of_le hc1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hc0)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have e1 : ∫ t in (0:ℝ)..c, t ^ n = c ^ (n + 1) / (n + 1) := by
    rw [integral_pow]; simp
  have e2 : ∫ t in c..1, ((2 - t) / κ) ^ n = ((2 - c) ^ (n + 1) - 1) / (κ ^ n * (n + 1)) := by
    have hd : ∀ t ∈ Set.uIcc c 1, HasDerivAt (fun t : ℝ => -(2 - t) ^ (n + 1) / (κ ^ n * (n + 1)))
        (((2 - t) / κ) ^ n) t := by
      intro t _
      have h := ((((hasDerivAt_id t).const_sub 2).pow (n + 1)).neg).div_const (κ ^ n * (n + 1))
      refine h.congr_deriv ?_
      simp only [id, Nat.add_sub_cancel]
      push_cast
      rw [div_pow]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
    ring
  have l1 : ∫ t in (0:ℝ)..c, t ^ n ≤ ∫ t in (0:ℝ)..c, a Ω t := by
    refine intervalIntegral.integral_mono_on hc0 (Continuous.intervalIntegrable (by fun_prop) _ _)
      hI1 fun t ht => low hc hk hi hκ hs ht.1 le_rfl ?_
    have := mul_le_mul_of_nonneg_right ht.2 hκ0.le
    linarith [ht.2]
  have l2 : ∫ t in c..1, ((2 - t) / κ) ^ n ≤ ∫ t in c..1, a Ω t := by
    refine intervalIntegral.integral_mono_on hc1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      hI2 fun t ht => low hc hk hi hκ hs (div_nonneg (by linarith [ht.2]) hκ0.le) ?_ ?_
    · rw [div_le_iff₀ hκ0]
      have := mul_le_mul_of_nonneg_right ht.1 hκ0.le
      linarith [ht.1]
    · rw [div_mul_cancel₀ _ hκ0.ne']
  rw [e1] at l1
  rw [e2] at l2
  refine le_trans (le_of_eq ?_) (add_le_add l1 l2)
  rw [← hck, hcdef, mul_pow, div_pow]
  field_simp
  ring

lemma bern (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : 1 + m * x + m * (m - 1) / 2 * x ^ 2 ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    refine le_trans ?_ h
    have h3 : 0 ≤ (m : ℝ) * (m - 1) / 2 * x ^ 3 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 0 ≤ (m : ℝ) - 1 := by linarith
        positivity
    push_cast
    nlinarith

lemma ratio (m : ℕ) (hm : 3 ≤ m) : 7 * (m : ℝ) ^ m ≤ 3 * (m + 1) ^ m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := bern (1 / m) (by positivity) m
  have h1 : (7 / 3 : ℝ) ≤ 1 + m * (1 / m) + m * (m - 1) / 2 * (1 / m) ^ 2 := by
    have : 1 + m * (1 / m) + m * (m - 1) / 2 * (1 / m) ^ 2 - 7 / 3 = ((m : ℝ) - 3) / (6 * m) := by
      field_simp; ring
    have : 0 ≤ ((m : ℝ) - 3) / (6 * m) := div_nonneg (by linarith) (by positivity)
    linarith
  have h2 : (1 + 1 / (m : ℝ)) ^ m = (m + 1) ^ m / m ^ m := by
    rw [← div_pow]; congr 1; field_simp
  rw [h2] at hb
  have := h1.trans hb
  rw [le_div_iff₀ (by positivity)] at this
  linarith

lemma fac (n : ℕ) (hn : 2 ≤ n) :
    (n.factorial : ℝ) * 2 ^ n / (n + 1) ^ n ≤ 2 * (6 / 7) ^ n - (3 / 4) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hr := ratio (n + 1) (by omega)
    push_cast at hr ⊢
    have key : ((n + 1).factorial : ℝ) * 2 ^ (n + 1) / ((n : ℝ) + 1 + 1) ^ (n + 1) ≤
        6 / 7 * ((n.factorial : ℝ) * 2 ^ n / (n + 1) ^ n) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n.factorial : ℝ) * 2 ^ n * 2 / 7)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
    have h3 : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
    have e1 : (6 / 7 : ℝ) ^ (n + 1) = (6 / 7) ^ n * (6 / 7) := pow_succ _ _
    have e2 : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4) ^ n * (3 / 4) := pow_succ _ _
    rw [e1, e2]
    linarith

end W265318

theorem OMA.solution : type_of% @OMA.S_mo_265318_c2.main := by
  refine ⟨fun n Ω κ hc hk hi hκ hs => W265318.part1 hc hk hi hκ hs, fun n Ω hn hc hk hi hs => ?_⟩
  refine le_trans ?_ (W265318.part1 hc hk hi (by norm_num) hs)
  have h := W265318.fac n hn
  rw [pow_succ, ← div_div]
  gcongr
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]
  norm_num [div_pow]
  have : (6:ℝ)^n = 2^n * 3^n := by rw [← mul_pow]; norm_num
  rw [this]; field_simp
