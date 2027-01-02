import OMAStatements.S_mo_38821_c2

section

open MeasureTheory ProbabilityTheory Real Set Filter OMA.S_mo_38821_c2
open scoped ENNReal

namespace MixedWaitingTime

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private instance : IsProbabilityMeasure clocks := by
  unfold clocks
  infer_instance

/- 边缘分布的计算改编自 proofs/mo-38821.lean。 -/
private theorem gamma_eq (a q : ℝ) :
    gammaMeasure a q = (volume.restrict (Ioi 0)).withDensity (gammaPDF a q) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← withDensity_indicator measurableSet_Ici,
    indicator_eq_self.2 (show Function.support (gammaPDF a q) ⊆ Ici 0 from
      fun x hx => not_lt.mp fun h => hx (gammaPDF_of_neg h)), gammaMeasure]

private theorem positive (f : ℝ → ℝ≥0∞) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)).withDensity f, 0 < y :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem pdf_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

/- 一个指数间隔的加入使整数形状加一。 -/
private theorem erlang_step (m : ℕ) {q : ℝ} (hq : 0 < q) :
    gammaMeasure (m + 1) q ∗ expMeasure q = gammaMeasure (m + 1 + 1) q := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (pdf_measurable _ _) (pdf_measurable _ _)]
  congr 1
  funext x
  have h : (fun u => gammaPDF (m + 1) q u * gammaPDF 1 q (-u + x)) = (Icc 0 x).indicator
      fun u => ENNReal.ofReal (q ^ m * q * q * exp (-(q * x)) / m.factorial * u ^ m) := by
    funext u
    by_cases hu : u ∈ Icc 0 x
    · have := hu.1
      rw [indicator_of_mem hu, gammaPDF_of_nonneg hu.1, gammaPDF_of_nonneg
        (by linarith [hu.2] : 0 ≤ -u + x), ← ENNReal.ofReal_mul (by positivity),
        Gamma_nat_eq_factorial, add_sub_cancel_right, rpow_add_one hq.ne',
        show -(q * x) = -(q * u) + -(q * (-u + x)) by ring, exp_add]
      simp only [rpow_natCast, Gamma_one, sub_self, rpow_zero, rpow_one]
      ring_nf
    · rw [indicator_of_notMem hu]
      obtain h | h := not_and_or.mp hu
      · rw [gammaPDF_of_neg (not_le.mp h), zero_mul]
      · rw [gammaPDF_of_neg (by linarith : -u + x < 0), mul_zero]
  rw [lconvolution_def, h, lintegral_indicator measurableSet_Icc]
  obtain hx | hx := lt_or_ge x 0
  · simp [hx, gammaPDF_of_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by have := hu.1; positivity),
    integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    integral_pow, gammaPDF_of_nonneg hx, add_sub_cancel_right,
    Gamma_add_one (by positivity), Gamma_nat_eq_factorial, rpow_add_one hq.ne',
    rpow_add_one hq.ne', ← Nat.cast_add_one, rpow_natCast, rpow_natCast]
  congr 1
  push_cast
  field_simp
  ring

private theorem gap_indep (q : ℝ) : iIndepFun (gap q) clocks :=
  iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ z => z / q) (by fun_prop)

private theorem coord_map (i : ℕ) : clocks.map (fun w => w i) = expMeasure 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i

private theorem gap_law {q : ℝ} (hq : 0 < q) (i : ℕ) :
    HasLaw (gap q i) (expMeasure q) clocks := by
  have := isProbabilityMeasure_expMeasure hq
  have hf : Measurable fun x : ℝ => x / q := by fun_prop
  refine HasLaw.comp ⟨hf.aemeasurable, ?_⟩
    ⟨(measurable_pi_apply i).aemeasurable, coord_map i⟩
  have := Measure.isProbabilityMeasure_map (μ := expMeasure 1) hf.aemeasurable
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic,
    (ext fun z => div_le_iff₀ hq : (fun z => z / q) ⁻¹' Iic x = Iic (x * q)), ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hq]
  simp only [mul_nonneg_iff_of_pos_left hq, one_mul, mul_comm x q]

private theorem gap_sum {q : ℝ} (hq : 0 < q) (m : ℕ) :
    HasLaw (∑ i ∈ Finset.range (m + 1), gap q i) (gammaMeasure (m + 1) q) clocks := by
  induction m with
  | zero => simpa [expMeasure] using gap_law hq 0
  | succ m ih =>
    have := isProbabilityMeasure_gammaMeasure (show 0 < (m : ℝ) + 1 by positivity) hq
    have := isProbabilityMeasure_expMeasure hq
    have hi := (gap_indep q).indepFun_finsetSum_of_notMem
      (fun i => by unfold gap; fun_prop) (i := m + 1) Finset.notMem_range_self
    rw [Finset.sum_range_succ, Nat.cast_succ, ← erlang_step m hq]
    exact hi.hasLaw_add ih (gap_law hq _)

private theorem arrival_meas (r : ℝ) (j : ℕ) : Measurable (arrival r j) := by
  unfold arrival gap
  fun_prop

private theorem arrival_law {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : k < n) :
    HasLaw (arrival r n) (gammaMeasure k r) ((excessLaw k r n).prod clocks) := by
  refine ⟨(arrival_meas r n).aemeasurable, Measure.ext fun s hs => ?_⟩
  have hA := arrival_meas r n hs
  have hd : Measurable (rateDensity k r n) := by unfold rateDensity; fun_prop
  rw [Measure.map_apply (arrival_meas r n) hs, Measure.prod_apply hA, excessLaw,
    lintegral_withDensity_eq_lintegral_mul _ hd (measurable_measure_prodMk_left hA),
    gamma_eq, withDensity_apply _ hs]
  calc
    _ = ∫⁻ y in Ioi 0, ∫⁻ x in s, rateDensity k r n y * gammaPDF n (r + y) x
        ∂volume.restrict (Ioi 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      obtain _ | m := n
      · exact absurd (hn.trans_eq Nat.cast_zero) hk.not_gt
      have h := gap_sum (add_pos hr hy) m
      rw [lintegral_const_mul _ (pdf_measurable _ _), ← withDensity_apply _ hs, ← gamma_eq,
        Nat.cast_succ, ← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hs]
      simp [arrival, preimage]
    _ = ∫⁻ x in s, (∫⁻ y in Ioi 0, rateDensity k r n y * gammaPDF n (r + y) x)
        ∂volume.restrict (Ioi 0) :=
      lintegral_lintegral_swap (Measurable.aemeasurable (by
        unfold rateDensity gammaPDF gammaPDFReal
        exact .mul (by fun_prop) (.ennreal_ofReal
          (.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop) (by fun_prop)))))
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)]
        with x (hx : 0 < x)
      have hb := sub_pos.mpr hn
      have h1 : ∫⁻ y in Ioi 0, gammaPDF (n - k) x y = 1 := by
        have := isProbabilityMeasure_gammaMeasure hb hx
        simpa [gamma_eq] using measure_univ (μ := gammaMeasure (n - k) x)
      rw [← mul_one (gammaPDF k r x), ← h1, ← lintegral_const_mul _ (pdf_measurable _ _)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
      have := Gamma_pos_of_pos hb
      have := Gamma_pos_of_pos hk
      have := Gamma_pos_of_pos (hk.trans hn)
      have := rpow_pos_of_pos (add_pos hr hy) n
      rw [rateDensity, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le,
        gammaPDF_of_nonneg hy.le, ← ENNReal.ofReal_mul' (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        show (n : ℝ) - 1 = k - 1 + (n - k) by ring, rpow_add hx,
        show -((r + y) * x) = -(r * x) + -(x * y) by ring, exp_add]
      congr 1
      field_simp

private theorem clocks_positive : ∀ᵐ w ∂clocks, ∀ i, 0 < w i := by
  refine ae_all_iff.mpr fun i =>
    ae_of_ae_map (p := fun x => 0 < x) (measurable_pi_apply i).aemeasurable ?_
  rw [coord_map, expMeasure, gamma_eq]
  exact positive _

/- 任意有限段单位时钟全不超过 1 的概率按几何级数趋于零，故不可能爆炸。 -/
private theorem clocks_diverge :
    ∀ᵐ w ∂clocks, Tendsto (fun n => ∑ i ∈ Finset.range n, w i) atTop atTop := by
  have hp : expMeasure 1 (Iic 1) < 1 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, if_pos zero_le_one, ENNReal.ofReal_lt_one]
    linarith [exp_pos (-(1 * 1))]
  have h : ∀ N, ∀ᵐ w ∂clocks, ∃ i ≥ N, 1 < w i := fun N => by
    refine ae_iff.2 (le_antisymm (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) fun n => ?_) zero_le)
    refine le_trans (measure_mono (t := Set.pi (Finset.Ico N (N + n)) fun _ => Iic 1)
      fun w hw i hi => not_lt.1 fun h => hw ⟨i, (Finset.mem_Ico.1 hi).1, h⟩) ?_
    rw [clocks, Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic]
    simp
  filter_upwards [clocks_positive, ae_all_iff.2 h] with w hw he
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => (hw i).le).mp fun hs => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually_le_const zero_lt_one)
  obtain ⟨i, hi, h1⟩ := he N
  exact h1.not_ge (hN i hi)

private theorem arrival_paths (r : ℝ) (hr : 0 < r) (k : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂(excessLaw k r n).prod clocks, StrictMono (fun j => arrival r j ω) ∧
      Tendsto (fun j => arrival r j ω) atTop atTop := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (positive _),
    Measure.quasiMeasurePreserving_snd.ae clocks_positive,
    Measure.quasiMeasurePreserving_snd.ae clocks_diverge] with ω hy hw hd
  have hq := add_pos hr hy
  refine ⟨strictMono_nat_of_lt_succ fun j => ?_, ?_⟩
  · simpa [arrival, Finset.sum_range_succ, gap] using div_pos (hw j) hq
  · simpa only [arrival, gap, Finset.sum_div] using hd.atTop_div_const hq

private theorem count_iff {r : ℝ} {ω : ℝ × (ℕ → ℝ)}
    (hm : StrictMono (fun j => arrival r j ω))
    (hd : Tendsto (fun j => arrival r j ω) atTop atTop) (j : ℕ) (hj : 0 < j) (t : ℝ) :
    j ≤ countAt r t ω ↔ arrival r j ω ≤ t := by
  have hb : BddAbove (range fun i => if arrival r i ω ≤ t then i else 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually_gt_atTop t)
    refine ⟨N, forall_mem_range.2 fun i => ?_⟩
    split_ifs with hi
    · exact le_of_not_ge fun h => (hN i h).not_ge hi
    · exact Nat.zero_le _
  refine ⟨fun h => ?_, fun h => le_ciSup_of_le hb j (if_pos h).ge⟩
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (Nat.lt_of_lt_of_le (Nat.sub_one_lt hj.ne') h)
  split_ifs at hi with h'
  · exact (hm.monotone (by omega)).trans h'
  · omega

private theorem first_hit {r : ℝ} {n : ℕ} {ω : ℝ × (ℕ → ℝ)} (hn : 0 < n)
    (hm : StrictMono (fun j => arrival r j ω))
    (hd : Tendsto (fun j => arrival r j ω) atTop atTop) :
    IsLeast {t : ℝ | 0 ≤ t ∧ n ≤ countAt r t ω} (arrival r n ω) :=
  ⟨⟨by simpa [arrival] using (hm hn).le, (count_iff hm hd n hn _).mpr le_rfl⟩,
    fun t ht => (count_iff hm hd n hn t).mp ht.2⟩

end MixedWaitingTime

open MixedWaitingTime in
theorem OMA.solution : type_of% @OMA.S_mo_38821_c2.main := by
  intro k r hk hr hnonint
  let n := ⌈k⌉₊
  have hkn : k < (n : ℝ) := lt_of_le_of_ne (Nat.le_ceil k) (hnonint n)
  have hn : 0 < n := Nat.cast_pos.mp (hk.trans hkn)
  have := isProbabilityMeasure_gammaMeasure hk hr
  have := (arrival_law hk hr hkn).isProbabilityMeasure
  have hμ : IsProbabilityMeasure (excessLaw k r n) := by
    simpa using Measure.isProbabilityMeasure_map (μ := (excessLaw k r n).prod clocks)
      measurable_fst.aemeasurable
  have hpaths := arrival_paths r hr k n
  refine ⟨hμ, this, ?_, fun t => ?_, ?_, (arrival_law hk hr hkn).congr ?_⟩
  · filter_upwards [positive _] with y hy
    exact ⟨hy, gap_indep _, gap_law (add_pos hr hy)⟩
  · exact .iSup fun j => .ite (measurableSet_le (arrival_meas r j) measurable_const)
      measurable_const measurable_const
  · filter_upwards [hpaths] with ω ⟨hm, hd⟩
    have h := count_iff hm hd
    refine ⟨hm, hd, ?_, fun s t hst => ?_, h, first_hit hn hm hd⟩
    · refine Nat.eq_zero_of_not_pos fun h' => (hm h').not_ge ?_
      simpa [arrival] using (h _ h' 0).mp le_rfl
    · refine le_of_not_gt fun h' => ?_
      have hs := (Nat.zero_le _).trans_lt h'
      exact h'.not_ge ((h _ hs t).mpr (((h _ hs s).mp le_rfl).trans hst))
  · filter_upwards [hpaths] with ω ⟨hm, hd⟩
    exact (first_hit hn hm hd).csInf_eq

end
