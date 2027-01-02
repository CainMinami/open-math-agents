import OMAStatements.S_mo_450548_c2

open MeasureTheory TopologicalSpace Set OMA.S_mo_450548_c2
open scoped NNReal ENNReal

namespace MO450548

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

/-- 在任意有限组时刻上按时间顺序加入观察点。旧事件的积分由鞅性质保持，
新越过阈值的路径则在当前时刻贡献至少 K。 -/
private theorem finiteMax (hM : Martingale M F P) (d : ℕ → ℝ≥0) (K : ℝ)
    (s : Finset ℕ) (t : ℝ≥0) (ht : ∀ i ∈ s, d i ≤ t) :
    (∫ _ in ⋃ i ∈ (s : Set ℕ), {ω | K ≤ M (d i) ω}, K ∂P) ≤
      ∫ ω in ⋃ i ∈ (s : Set ℕ), {ω | K ≤ M (d i) ω}, M t ω ∂P := by
  let E := fun i => {ω | K ≤ M (d i) ω}
  let A := fun s : Finset ℕ => ⋃ i ∈ (s : Set ℕ), E i
  have hm (v : ℝ≥0) (i : ℕ) (hi : d i ≤ v) : MeasurableSet[F v] (E i) :=
    measurableSet_le measurable_const (hM.stronglyAdapted.adapted.measurable_le hi)
  change (∫ _ in A s, K ∂P) ≤ ∫ ω in A s, M t ω ∂P
  induction s using Finset.induction_on_max_value d generalizing t with
  | empty => simp [A]
  | insert i s _ hmax ih =>
    have hi := ht i (Finset.mem_insert_self i s)
    have hs : MeasurableSet[F (d i)] (A s) :=
      MeasurableSet.biUnion s.countable_toSet fun j hj => hm _ j (hmax j hj)
    have he := hm (d i) i le_rfl
    have hu : A (insert i s) = (E i \ A s) ∪ A s := by
      simp only [A, Finset.coe_insert, biUnion_insert]
      ext ω; simp only [mem_union, mem_sdiff]; tauto
    have hd : Disjoint (E i \ A s) (A s) := disjoint_sdiff_left
    have hs' := F.le (d i) _ hs
    rw [hu, ← hM.setIntegral_eq hi ((he.diff hs).union hs),
      setIntegral_union hd hs' (integrable_const K).integrableOn (integrable_const K).integrableOn,
      setIntegral_union hd hs' (hM.integrable _).integrableOn (hM.integrable _).integrableOn]
    exact add_le_add
      (setIntegral_mono_on (integrable_const K).integrableOn (hM.integrable _).integrableOn
        (F.le _ _ (he.diff hs)) fun _ h => h.1) (ih _ hmax)

/-- 非负鞅在任意给定的可数时刻族上几乎处处有界。 -/
private theorem bounded (hM : Martingale M F P) (hn : ∀ t ω, 0 ≤ M t ω)
    (d : ℕ → ℝ≥0) : ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ i, M (d i) ω ≤ K := by
  let B := {ω | ¬ ∃ K : ℝ, ∀ i, M (d i) ω ≤ K}
  let C := ∫ ω, M 0 ω ∂P
  have hC : 0 ≤ C := integral_nonneg (hn 0)
  rw [ae_iff]
  change P B = 0
  by_contra hb
  have hp : 0 < (P B).toReal := ENNReal.toReal_pos hb (measure_ne_top _ _)
  let K := (C + 1) / (P B).toReal
  have hK : 0 < K := by unfold K; positivity
  let A := fun s : Finset ℕ => ⋃ i ∈ (s : Set ℕ), {ω | K ≤ M (d i) ω}
  have hsub : B ⊆ ⋃ s, A s := by
    intro ω hω
    have h : ¬ ∀ i, M (d i) ω ≤ K := fun h => hω ⟨K,h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact mem_iUnion.mpr ⟨{i}, mem_iUnion₂.mpr ⟨i, by simp, (lt_of_not_ge hi).le⟩⟩
  have hmono : Monotone A := by
    intro s t hst ω hω
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨i, hst hi, hv⟩
  have hbound : P B ≤ ENNReal.ofReal (C / K) := by
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun s => ?_
    let t := s.sup d
    have h := finiteMax hM d K s t (fun i hi => Finset.le_sup hi)
    have hm : (∫ ω, M 0 ω ∂P) = ∫ ω, M t ω ∂P := by
      simpa using hM.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
    rw [setIntegral_const, smul_eq_mul] at h
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hC hK.le),
      le_div_iff₀ hK]
    exact h.trans ((setIntegral_le_integral (hM.integrable t) (ae_of_all P (hn t))).trans hm.ge)
  have hh := (le_div_iff₀ hK).mp
    (ENNReal.toReal_le_of_le_ofReal (div_nonneg hC hK.le) hbound)
  rw [mul_comm, div_mul_cancel₀ _ hp.ne'] at hh
  linarith

omit m in
/-- 以 u(t) = 1 + c t 测试联合鞅问题。耗散条件使补偿积分非正。 -/
private theorem dominates (X W : ℝ≥0 → Ω → ℝ) (b a : ℝ → ℝ)
    (c : ℝ) (hc : 0 < c) (hba : ∀ x, 2 * b x + (a x)^2 ≤ -c)
    (t : ℝ≥0) (ω : Ω) :
    (1 + c * (t : ℝ)) * (X t ω)^2 ≤
      compensated X W b a 1 0 0 (fun s => 1 + c * s) (fun _ => c) t ω := by
  simp only [compensated, one_mul, mul_one, zero_mul, add_zero]
  rw [le_sub_iff_add_le]
  apply add_le_of_nonpos_right
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg t.2
  intro s hs
  apply neg_nonneg.mpr
  let x := X s.toNNReal ω
  have hw : 0 ≤ 1 + c * s := by have := hs.1; positivity
  have h : c + (1 + c * s) * (2 * b x + (a x)^2) ≤ 0 := by
    have hl := mul_le_mul_of_nonneg_left (hba x) hw
    have hcs := mul_nonneg (sq_nonneg c) hs.1
    linarith
  calc
    c * x^2 + (1 + c * s) * (2 * x * x * b x + (x * a x)^2) =
        (c + (1 + c * s) * (2 * b x + (a x)^2)) * x^2 := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg x)

end MO450548

open MO450548

theorem OMA.solution : type_of% @OMA.S_mo_450548_c2.main := by
  intro Ω m P hP F X W x₀ b a _ _ hsol hd r θ hr _
  obtain ⟨c, hc, hba⟩ := hd
  obtain ⟨_, _, _, hpaths, htest⟩ := hsol
  let M := compensated X W b a 1 0 0 (fun s => 1 + c * s) (fun _ => c)
  have hM : Martingale M F P := by
    apply htest 1 0 0 _ _ continuous_const
    intro s
    simpa using ((hasDerivAt_id' s).const_mul c).const_add (1 : ℝ)
  have hdom := dominates X W b a c hc hba
  have hn : ∀ t ω, 0 ≤ M t ω := by
    intro t ω
    exact le_trans (by positivity) (hdom t ω)
  filter_upwards [hpaths, bounded hM hn (denseSeq ℝ≥0)] with ω hpath hb
  obtain ⟨K, hk⟩ := hb
  have hx : ∀ t : ℝ≥0, (1 + c * (t : ℝ)) * (X t ω)^2 ≤ K := by
    intro t
    refine (denseRange_denseSeq ℝ≥0).induction_on
      (p := fun s : ℝ≥0 => (1 + c * (s : ℝ)) * (X s ω)^2 ≤ K) t ?_
      (fun i => (hdom _ ω).trans (hk i))
    exact isClosed_le ((continuous_const.add
      (continuous_const.mul NNReal.continuous_coe)).mul (hpath.2.pow 2)) continuous_const
  have hr' : 0 < (r : ℝ) := NNReal.coe_lt_coe.mpr hr
  have hcr : 0 < c * (r : ℝ)^2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (K / (c * (r : ℝ)^2)))
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnK := (div_lt_iff₀ hcr).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  refine ⟨⟨n, hn0.le⟩, NNReal.coe_lt_coe.mp hn0, ?_⟩
  intro t ht
  have ht' : (n : ℝ) ≤ (t : ℝ) := ht.1
  by_contra! h
  have hsq : (r : ℝ)^2 ≤ (X t ω)^2 := by
    simpa using pow_le_pow_left₀ hr'.le h 2
  have hle := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + c * (t : ℝ) by positivity)
  have htime := mul_le_mul_of_nonneg_right ht' hcr.le
  linarith [hx t, sq_nonneg (r : ℝ)]
