import OMAStatements.S_mo_211735_c2
open MeasureTheory Filter Topology TopologicalSpace OMA.S_mo_211735_c2
open scoped ENNReal
noncomputable section

private theorem normSeries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (C : ℝ) (h : ∀ n, ‖u n‖ ≤ C) :
    Summable (fun n : ℕ => ‖(1/2 : ℝ)^n • u n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _ ) ?_
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (h n) (by positivity)

/-- 每步将逼近误差放大两倍，下一余项的范数始终小于一。 -/
private theorem expandDigits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ → E) (hd : DenseRange d) (x : E) :
    ∃ i : ℕ → ℕ, (∀ n, ‖d (i n)‖ ≤ ‖x‖ + 2) ∧
      HasSum (fun n : ℕ => (1 / 2 : ℝ)^n • d (i n)) x := by
  choose pick hp using fun y : E => Metric.denseRange_iff.mp hd y (1/2) (by norm_num)
  let r : ℕ → E := Nat.rec x (fun _ y => (2 : ℝ) • (y - d (pick y)))
  let i := fun n => pick (r n)
  have step (n : ℕ) : r (n+1) = (2 : ℝ) • (r n - d (i n)) := rfl
  have err (n : ℕ) : ‖r n - d (i n)‖ < 1/2 := by
    rw [← dist_eq_norm]
    exact hp (r n)
  have rb (n : ℕ) : ‖r n‖ ≤ ‖x‖ + 1 := by
    cases n with
    | zero => change ‖x‖ ≤ _; linarith
    | succ n =>
      rw [step, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [err n, norm_nonneg x]
  have db (n : ℕ) : ‖d (i n)‖ ≤ ‖x‖ + 2 := by
    have h := norm_sub_le (r n) (r n - d (i n))
    rw [sub_sub_cancel] at h
    linarith [err n, rb n]
  refine ⟨i, db, ?_⟩
  apply (hasSum_iff_tendsto_nat_of_summable_norm (normSeries (d ∘ i) _ db)).mpr
  have tel (n : ℕ) :
      (∑ j ∈ Finset.range n, (1/2 : ℝ)^j • d (i j)) = x - (1/2 : ℝ)^n • r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, step, pow_succ, smul_smul]
      ring_nf
      module
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (‖x‖ + 1)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro n
  simp only [Function.comp_apply]
  rw [tel, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (rb n) (by positivity)

private abbrev Profile := BoundedContinuousFunction ℝ ℝ
private abbrev K (N : ℕ) := Lp ℝ 1 (win N)

private abbrev embedK (N : ℕ) : Profile →L[ℝ] K N :=
  BoundedContinuousFunction.toLp 1 (win N) ℝ

private theorem profiles (N : ℕ) : ∃ d : ℕ → Profile, DenseRange (embedK N ∘ d) := by
  have hd : DenseRange (embedK N) :=
    BoundedContinuousFunction.toLp_denseRange ℝ (win N) ℝ ENNReal.one_ne_top
  let S := Set.range (embedK N)
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : Nonempty S := ⟨⟨_, 0, rfl⟩⟩
  choose d h using fun n => Set.mem_range.mp (denseSeq S n).property
  refine ⟨d, ?_⟩
  have hs : DenseRange (Subtype.val : S → K N) := by
    rw [DenseRange, Subtype.range_val]
    exact hd
  convert hs.comp (denseRange_denseSeq S) continuous_subtype_val using 1
  exact funext h

private theorem cost (N : ℕ) (d : Profile) :
    ‖embedK N d‖ = ∫ t, ‖d t‖ ∂win N := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 1 (win N) ℝ d |>.fun_comp norm)

/-- 固定求值点后，卷积是核空间上的连续线性泛函。 -/
private theorem transfer (N : ℕ) (d : ℕ → Profile) (g : ℝ → ℝ) (hg : OMA.S_mo_211735_c2.regular g)
    (u : K N) (k : ℝ → ℝ) (hk : ⇑u =ᵐ[win N] k)
    (hs : HasSum (fun n : ℕ => (1/2 : ℝ)^n • embedK N (d n)) u) (x : ℝ) :
    HasSum (fun n : ℕ => (1/2 : ℝ)^n * avg N (d n) g x) (avg N k g x) := by
  have hb := hg N x
  let L : K N →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (win N) 1 ∞).flip (hb.toLp _)
  have ev (v : K N) (f : ℝ → ℝ) (hv : ⇑v =ᵐ[win N] f) : L v = avg N f g x := by
    dsimp only [L, ContinuousLinearMap.flip_apply]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae (hv.mul hb.coeFn_toLp)
  have ed (n : ℕ) : L (embedK N (d n)) = avg N (d n) g x :=
    ev _ _ (BoundedContinuousFunction.coeFn_toLp 1 (win N) ℝ (d n))
  simpa only [Function.comp_def, map_smul, ed, ev u k hk, smul_eq_mul] using hs.map L L.continuous

theorem OMA.solution : type_of% @OMA.S_mo_211735_c2.main := by
  choose P hd using profiles
  -- 只保留范数不超过三的核，单位球中的元素仍有完整展开。
  let D : ℕ → ℕ → Profile := fun N j =>
    if ‖embedK N (P N j)‖ ≤ 3 then P N j else 0
  have bound (N j : ℕ) : ‖embedK N (D N j)‖ ≤ 3 := by
    unfold D
    split
    · assumption
    · simp
  refine ⟨D, fun N j => by rw [← cost]; exact bound N j, ?_⟩
  intro A ha
  constructor
  · intro h g hg N i
    obtain ⟨u, hu⟩ := (normSeries (fun n => embedK N (D N (i n))) 3
      (fun n => bound N (i n))).of_norm
    exact ⟨avg N u g, (h g hg N u (L1.integrable_coeFn u)).2,
      transfer N (D N ∘ i) g (ha g hg) u u (Filter.EventuallyEq.rfl) hu⟩
  · intro h g hg N k hk
    refine ⟨fun x => hk.mul_of_top_left (ha g hg N x), ?_⟩
    let c := ‖hk.toL1 k‖ + 1
    have hc : 0 < c := by unfold c; positivity
    let u := c⁻¹ • hk.toL1 k
    have hu : ‖u‖ ≤ 1 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
        inv_mul_le_iff₀ hc, mul_one]
      unfold c
      linarith
    obtain ⟨i, hi, hs⟩ := expandDigits _ (hd N) u
    have di : D N ∘ i = P N ∘ i := by
      funext n
      exact if_pos ((hi n).trans (by linarith))
    obtain ⟨f, hf, he⟩ := h g hg N i
    have hs' : HasSum (fun n : ℕ => (1/2 : ℝ)^n • embedK N ((D N ∘ i) n)) u := by
      rw [di]
      exact hs
    have hu' : ⇑u =ᵐ[win N] (fun t => c⁻¹ * k t) := by
      filter_upwards [Lp.coeFn_smul c⁻¹ (hk.toL1 k), hk.coeFn_toL1] with t ht ht'
      exact ht.trans (congrArg (fun z => c⁻¹ * z) ht')
    have eq : avg N k g = c • f := by
      funext x
      have e := (transfer N (D N ∘ i) g (ha g hg) u _ hu' hs' x).unique (he x)
      rw [Pi.smul_apply, ← e, smul_eq_mul]
      unfold avg
      simp only [mul_assoc, integral_const_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [eq]
    exact A.smul_mem c hf

end
