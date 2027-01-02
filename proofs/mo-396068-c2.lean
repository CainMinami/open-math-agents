import OMAStatements.S_mo_396068_c2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_396068_c2

namespace RademacherCriterion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool}

/- 单列的部分和是鞅。方差可加给出一致的二阶矩界。 -/
private theorem column_limit (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i b, μ {ω | X i ω = b} = (2⁻¹ : ℝ≥0∞))
    (b : ℕ → ℝ) (hb : Summable (fun i => (b i) ^ 2)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, b i * sign (X i ω)) atTop (𝓝 (Z ω)) := by
  let g (i : ℕ) (x : Bool) := b i * sign x
  let Y (i : ℕ) := g i ∘ X i
  have hg (i) : Measurable (g i) := measurable_of_finite _
  have hY (i) : StronglyMeasurable (Y i) := ((hg i).comp (hm i)).stronglyMeasurable
  have hI : iIndepFun Y μ := hi.comp g hg
  have h2 (i) : MemLp (Y i) 2 μ := by
    refine MemLp.of_bound (hY i).aestronglyMeasurable |b i| (ae_of_all _ fun ω => ?_)
    simp only [Y, Function.comp_apply, g, Real.norm_eq_abs, abs_mul]
    cases X i ω <;> simp [sign]
  have h0 (i) : ∫ ω, Y i ω ∂μ = 0 := by
    have hgi : Integrable (g i) (μ.map (X i)) := Integrable.of_finite
    have hp (x : Bool) : (μ.map (X i)) {x} = (2⁻¹ : ℝ≥0∞) := by
      rw [Measure.map_apply (hm i) (measurableSet_singleton _)]
      exact hf i x
    change ∫ ω, g i (X i ω) ∂μ = 0
    rw [← integral_map (hm i).aemeasurable (hg i).aestronglyMeasurable,
      integral_fintype hgi, Fintype.sum_bool]
    simp [measureReal_def, hp, g, sign]
  have hv (i) : variance (Y i) μ = b i ^ 2 := by
    rw [variance_of_integral_eq_zero (hY i).measurable.aemeasurable (h0 i)]
    have hs (ω) : Y i ω ^ 2 = b i ^ 2 := by
      simp only [Y, Function.comp_apply, g]
      cases X i ω <;> simp [sign]
    simp [hs]
  let F := Filtration.natural Y hY
  let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), Y i
  have hS2 (n) : MemLp (S n) 2 μ := memLp_finsetSum' _ fun i _ => h2 i
  have hS1 (n) : Integrable (S n) μ := (hS2 n).integrable (by norm_num)
  have ha : StronglyAdapted F S := by
    intro n
    refine Finset.stronglyMeasurable_sum _ fun i hi' => ?_
    exact (Filtration.stronglyAdapted_natural hY i).mono
      (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi')))
  have hM : Martingale S F μ := by
    refine martingale_of_condExp_sub_eq_zero_nat ha hS1 fun n => ?_
    have hd : S (n + 1) - S n = Y (n + 1) := by
      simp [S, Finset.sum_range_succ]
    rw [hd]
    have h := hI.condExp_natural_ae_eq_of_lt hY (Nat.lt_succ_self n)
    rw [h0] at h
    exact h
  let R := (1 + ∑' i, b i ^ 2).toNNReal
  have hbound (n) : eLpNorm (S n) 1 μ ≤ (R : ℝ≥0∞) := by
    have hs0 : ∫ ω, S n ω ∂μ = 0 := by
      simp only [S, Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => (h2 i).integrable (by norm_num))]
      simp [h0]
    have hs2 : (∫ ω, S n ω ^ 2 ∂μ) ≤ ∑' i, b i ^ 2 := by
      rw [← variance_of_integral_eq_zero (hS2 n).aestronglyMeasurable.aemeasurable hs0]
      unfold S
      rw [IndepFun.variance_sum (fun i _ => h2 i) (fun _ _ _ _ h => hI.indepFun h)]
      simp only [hv]
      exact hb.sum_le_tsum _ fun i _ => sq_nonneg _
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hS1 n)]
    change _ ≤ ENNReal.ofReal (1 + ∑' i, b i ^ 2)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ ω, 1 + S n ω ^ 2 ∂μ := by
        refine integral_mono (hS1 n).norm ((integrable_const _).add (hS2 n).integrable_sq)
          fun ω => ?_
        change ‖S n ω‖ ≤ 1 + S n ω ^ 2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (S n ω + 1), sq_nonneg (S n ω - 1)]
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hS2 n).integrable_sq]
        simpa using hs2
  refine ⟨F.limitProcess S μ, Filtration.stronglyMeasurable_limit_process'.measurable, ?_⟩
  filter_upwards [hM.submartingale.ae_tendsto_limitProcess hbound] with ω hω
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [S, Finset.sum_apply, Y, Function.comp_apply, g] using hω

/- 各符号向量对应互不相交的纤维，每个纤维的概率为 2^(-n)。 -/
omit [IsProbabilityMeasure μ] in
private theorem finite_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i b, μ {ω | X i ω = b} = (2⁻¹ : ℝ≥0∞))
    (a : ℕ → ℕ → ℝ) (C k n : ℕ) :
    μ {ω | ∃ j < k, (C : ℝ) < ∑ i ∈ Finset.range n, a i j * sign (X i ω)} =
      ((badSigns a C k n).card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  let f (ω : Ω) (i : Fin n) := X i ω
  have hfm : Measurable f := measurable_pi_lambda _ fun i => hm i
  have hmass (σ : Fin n → Bool) : μ (f ⁻¹' {σ}) = (2⁻¹ : ℝ≥0∞) ^ n := by
    have he : f ⁻¹' {σ} = ⋂ i : Fin n, {ω | X i ω = σ i} := by
      ext ω
      simp [funext_iff, f]
    rw [he]
    have hI : iIndepFun (fun i : Fin n => X i) μ := hi.precomp Fin.val_injective
    rw [hI.meas_iInter (s := fun i : Fin n => {ω | X i ω = σ i})
      (fun i => ⟨{σ i}, measurableSet_singleton _, rfl⟩)]
    simp [hf]
  have he : {ω | ∃ j < k, (C : ℝ) < ∑ i ∈ Finset.range n, a i j * sign (X i ω)} =
      f ⁻¹' (↑(badSigns a C k n) : Set (Fin n → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, badSigns,
      Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [f, ← Fin.sum_univ_eq_sum_range]
  rw [he, ← sum_measure_preimage_singleton _ (fun σ _ => hfm (measurableSet_singleton σ))]
  simp [hmass, nsmul_eq_mul]

/- 由上连续性，递减事件的交若概率严格小于 ε，则某一项已经满足该界。 -/
private theorem small_term {A : ℕ → Set Ω} {ε : ℝ≥0∞}
    (hA : Antitone A) (hm : ∀ n, MeasurableSet (A n)) (h : μ (⋂ n, A n) < ε) :
    ∃ n, μ (A n) < ε := by
  rw [hA.measure_iInter (fun n => (hm n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩, iInf_lt_iff] at h
  exact h

/- 双向传递时用严格不等式留出余量，以允许极限分布在阈值上有原子。 -/
private theorem bounds_iff (S : ℕ → ℕ → Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (hm : ∀ j n, Measurable (S j n)) (hz : ∀ j, Measurable (Z j))
    (hc : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => S j n ω) atTop (𝓝 (Z j ω))) :
    (∀ᵐ ω ∂μ, BddAbove (Set.range (fun j => Z j ω))) ↔
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
      μ {ω | ∃ j < k, (C : ℝ) < S j n ω} ≤ ε := by
  constructor
  · intro hb ε hε
    let A (C : ℕ) := ⋃ j, {ω | (C : ℝ) ≤ Z j ω}
    have hA : Antitone A := by
      intro c d h ω hω
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
      exact Set.mem_iUnion.mpr ⟨j, le_trans (show (c : ℝ) ≤ d from Nat.cast_le.mpr h) (show (d : ℝ) ≤ Z j ω from hj)⟩
    have hAm (C) : MeasurableSet (A C) :=
      MeasurableSet.iUnion fun j => measurableSet_le measurable_const (hz j)
    have hnull : μ (⋂ C, A C) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hb] with ω hω
      obtain ⟨M, hM⟩ := hω
      obtain ⟨C, hC⟩ := exists_nat_gt M
      intro hh
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hh C)
      exact (not_le.mpr hC) (le_trans hj (hM (Set.mem_range_self j)))
    obtain ⟨C, hC⟩ := small_term hA hAm (hnull.trans_lt hε)
    refine ⟨C, fun k => ?_⟩
    let E (n : ℕ) := ⋃ j, ⋃ (_ : j < k), {ω | (C : ℝ) < S j n ω}
    let T (N : ℕ) := ⋃ n, ⋃ (_ : N ≤ n), E n
    have hT : Antitone T := by
      intro l m hl ω hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
      obtain ⟨h, hw'⟩ := Set.mem_iUnion.mp hn
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hl.trans h, hw'⟩⟩
    have hTm (N) : MeasurableSet (T N) :=
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
          measurableSet_lt measurable_const (hm j n)
    have hle : μ (⋂ N, T N) ≤ μ (A C) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω
      intro hall
      by_contra hout
      have hlt (j) : Z j ω < C :=
        lt_of_not_ge fun hj => hout (Set.mem_iUnion.mpr ⟨j, hj⟩)
      have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range k, S j n ω < C :=
        (Finset.eventually_all _).mpr fun j _ => (hω j).eventually (gt_mem_nhds (hlt j))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hh : ω ∈ T N := Set.mem_iInter.mp hall N
      simp only [T, E, Set.mem_iUnion, Set.mem_ofPred_eq] at hh
      obtain ⟨n, hn, j, hj, hgt⟩ := hh
      exact (not_lt.mpr (hN n hn j (Finset.mem_range.mpr hj)).le) hgt
    obtain ⟨N, hN⟩ := small_term hT hTm (hle.trans_lt hC)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_trans (measure_mono ?_) hN.le
    rintro ω ⟨j, hj, hgt⟩
    simp only [T, E, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, hn, j, hj, hgt⟩
  · intro h
    rw [ae_iff]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (bot_le)
    obtain ⟨C, hC⟩ := h ε hε
    let B (k : ℕ) := {ω | ∃ j < k, (C : ℝ) < Z j ω}
    have hB : Monotone B := by
      rintro k l hk ω ⟨j, hj, hgt⟩
      exact ⟨j, hj.trans_le hk, hgt⟩
    have hsub : {ω | ¬ BddAbove (Set.range (fun j => Z j ω))} ⊆ ⋃ k, B k := by
      intro ω hw
      by_contra hout
      apply hw
      refine ⟨C, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact le_of_not_gt fun hgt =>
        hout (Set.mem_iUnion.mpr ⟨j+1, j, Nat.lt_succ_self j, hgt⟩)
    refine (measure_mono hsub).trans ?_
    rw [hB.measure_iUnion]
    refine iSup_le fun k => ?_
    let D (N : ℕ) := {ω | ∀ n ≥ N, ∃ j < k, (C : ℝ) < S j n ω}
    have hD : Monotone D := fun _ _ h _ hω n hn => hω n (h.trans hn)
    have hle : μ (B k) ≤ μ (⋃ N, D N) := by
      apply measure_mono_ae
      filter_upwards [hc] with ω hω
      rintro ⟨j, hj, hgt⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hω j).eventually (lt_mem_nhds hgt))
      exact Set.mem_iUnion.mpr ⟨N, fun n hn => ⟨j, hj, hN n hn⟩⟩
    rw [hD.measure_iUnion] at hle
    refine hle.trans (iSup_le fun N => ?_)
    obtain ⟨n, hn, hμ⟩ := ((eventually_ge_atTop N).and (hC k)).exists
    exact le_trans (measure_mono (fun _ hw => hw n hn)) hμ

end RademacherCriterion

open RademacherCriterion

theorem OMA.solution : type_of% @OMA.S_mo_396068_c2.main := by
  intro Ω m μ hμ X a hm hi hf ha
  let S (j n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, a i j * sign (X i ω)
  have hsm (j n) : Measurable (S j n) := by
    exact Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_of_finite sign).comp (hm i))
  choose Z hz hc using fun j => column_limit hm hi hf (fun i => a i j) (ha j)
  have hall : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => S j n ω) atTop (𝓝 (Z j ω)) :=
    ae_all_iff.mpr hc
  unfold finiteTest
  simp_rw [← finite_law hm hi hf a]
  rw [← bounds_iff S Z hsm hz hall]
  constructor
  · intro h
    filter_upwards [h, hall] with ω hw hω
    obtain ⟨z, hlim, hb⟩ := hw
    have he : z = fun j => Z j ω := funext fun j => tendsto_nhds_unique (hlim j) (hω j)
    exact he ▸ hb
  · intro h
    filter_upwards [h, hall] with ω hw hω
    exact ⟨fun j => Z j ω, hω, hw⟩
