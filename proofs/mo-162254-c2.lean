import OMAStatements.S_mo_162254_c2

open OMA.S_mo_162254_c2 MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ENNReal

noncomputable section
namespace CovExample

/- 有限变差项只改变 Jordan 分解中的两个递增函数。 -/
theorem samePart {Ω : Type} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {V H X I K : Proc Ω} (h : Decomposition F P V H X I K)
    (M : Proc Ω) : IsContinuousPart F P V M ↔ IsContinuousPart F P I M := by
  obtain ⟨_, _, _, _, _, _, hk⟩ := h
  constructor
  · rintro ⟨hm, D, hd, h0, ho, hv⟩
    refine ⟨hm, D, hd, h0, ho, ?_⟩
    filter_upwards [hk, hv] with w hw hA
    obtain ⟨A, B, ha, hb, he⟩ := hA
    refine ⟨fun t => A t + K t w, fun t => B t + V 0 w, ha.add hw.2.1,
      hb.add monotone_const, fun t => ?_⟩
    linarith only [he t, hw.2.2 t]
  · rintro ⟨hm, D, hd, h0, ho, hi⟩
    refine ⟨hm, D, hd, h0, ho, ?_⟩
    filter_upwards [hk, hi] with w hw hA
    obtain ⟨A, B, ha, hb, he⟩ := hA
    refine ⟨fun t => A t + V 0 w, fun t => B t + K t w, ha.add monotone_const,
      hb.add hw.2.1, fun t => ?_⟩
    rw [hw.2.2 t, he t]
    ring

/- 时刻 1 揭晓公平硬币。此前过滤平凡，此后包含所有事件。 -/
def law : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure law where
  measure_univ := by simp [law, ENNReal.inv_two_add_inv_two]

def info : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if t < 1 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hi : i < 1
    · simp [hi]
    · simp [hi, not_lt.mpr ((le_of_not_gt hi).trans hij)]
  le' t := by split <;> simp

def coin (w : Bool) : ℝ := if w then 1 else -1

def noise (t : ℝ≥0) : Bool → ℝ := if t < 1 then fun _ => 0 else coin

theorem fair : Martingale noise info law := by
  have hav : ∫ w, coin w ∂law = 0 := by
    unfold law
    rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [coin]
  have he : noise = fun t => law[coin | info t] := by
    funext t
    by_cases ht : t < 1
    · have hf : info t = ⊥ := if_pos ht
      rw [hf, condExp_bot, hav, noise, if_pos ht]
    · have hf : info t = (inferInstance : MeasurableSpace Bool) := if_neg ht
      rw [hf, noise, if_neg ht]
      exact (condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite).symm
  rw [he]
  exact martingale_condExp coin info law

theorem stepPaths (Y : Proc Bool) (a b : Bool → ℝ)
    (h : ∀ t w, Y t w = if t < 1 then a w else b w) : Cadlag law Y := by
  refine ae_of_all _ fun w t => ⟨?_, ?_⟩
  · change Tendsto (fun s => Y s w) (𝓝[≥] t) (𝓝 (Y t w))
    apply tendsto_const_nhds.congr'
    by_cases ht : t < 1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
      simp [h, ht, show s < 1 from hs]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [h, ht, not_lt.mpr ((le_of_not_gt ht).trans (show t ≤ s from hs))]
  · by_cases ht : t ≤ 1
    · refine ⟨a w, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [h, (show s < t from hs).trans_le ht]
    · refine ⟨b w, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge ht))] with s hs
      simp [h, not_lt.mpr (show 1 < s from hs).le]

theorem noisePaths : Cadlag law noise := by
  apply stepPaths noise (fun _ => 0) coin
  intro t w
  unfold noise
  split <;> rfl

/- 对任意可预测 G，积分为 G₁ X_t。这里验证整个积分算子，包括支配收敛。 -/
theorem unitIntegral : HasIntegralProcess info law (fun _ _ => 1) noise noise := by
  refine ⟨stronglyMeasurable_const, fair.1, noisePaths, fun G t w => G 1 w * noise t w,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ => Measurable.of_discrete.aestronglyMeasurable
  · intro G L c d _ _ a t
    apply ae_of_all
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro s Z _ _ t
    apply ae_of_all
    intro w
    by_cases hs : s < 1
    · have hmin := lt_of_le_of_lt (min_le_right t s) hs
      simp [noise, hs, hmin]
    · by_cases ht : t < 1
      · have hmin := lt_of_le_of_lt (min_le_left t s) ht
        simp [noise, hs, ht, hmin]
      · have hmin := not_lt.mpr (le_min (le_of_not_gt ht) (le_of_not_gt hs))
        simp [noise, hs, ht, hmin]
  · intro Z _ _ t
    exact ae_of_all _ fun w => by simp
  · intro G L c _ _ h t
    apply tendstoInMeasure_of_tendsto_ae (fun _ => Measurable.of_discrete.aestronglyMeasurable)
    exact ae_of_all _ fun w => (h 1 w).mul tendsto_const_nhds
  · intro t
    exact ae_of_all _ fun w => one_mul _

def cost (k : ℝ) (t : ℝ≥0) : ℝ := if t < 1 then 0 else k

def wealth (k : ℝ) : Proc Bool := (fun t _ => 4 - cost k t) + noise

theorem increasing {k : ℝ} (hk : 0 ≤ k) : Monotone (cost k) := by
  intro i j hij
  by_cases hj : j < 1
  · simp [cost, hj, hij.trans_lt hj]
  · simp only [cost, if_neg hj]
    split <;> simp [hk]

theorem admissible (k : ℝ) (hk : 0 ≤ k) (hu : k ≤ 1) :
    Decomposition info law (wealth k) (fun _ _ => 1) noise noise (fun t _ => cost k t) := by
  refine ⟨?_, ?_, ?_, ⟨fair.1, noisePaths, Locally.of_prop fair⟩, unitIntegral,
    fun _ => stronglyMeasurable_const, ?_⟩
  · apply Supermartingale.add_martingale _ fair
    refine ⟨fun _ => stronglyMeasurable_const, ?_, fun _ => integrable_const _⟩
    intro i j hij
    rw [condExp_const (info.le i)]
    exact ae_of_all _ fun _ => sub_le_sub_left (increasing hk hij) _
  · apply stepPaths (wealth k) (fun _ => 4) (fun w => 4 - k + coin w)
    intro t w
    by_cases ht : t < 1 <;> simp [wealth, cost, noise, ht]
  · refine ae_of_all _ fun w t => ?_
    by_cases ht : t < 1
    · norm_num [wealth, cost, noise, ht]
    · cases w <;> simp [wealth, cost, noise, coin, ht] <;> linarith
  · refine ae_of_all _ fun w => ⟨by simp [cost], increasing hk, fun t => ?_⟩
    simp [wealth, noise, cost]
    ring

def value (k : ℝ) (w : Bool) : ℝ := (coin w - k) * coin w

/- t = 1 时，任意等距分割都只有最后一段的增量乘积可能非零。 -/
theorem realized (k : ℝ) (n : ℕ) (w : Bool) :
    covSum (wealth k) noise 1 n w = value k w := by
  have hlt (i : ℕ) (hi : i ≤ n) : grid 1 n i < 1 := by
    rw [grid, one_mul, div_lt_one (by positivity)]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hi) (lt_add_one _)
  have hend : grid 1 n (n + 1) = 1 := by
    rw [grid, one_mul, Nat.cast_add, Nat.cast_one, div_self (by positivity)]
  rw [covSum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [wealth, noise, cost, hend, hlt n le_rfl, value]
    left
    ring
  · intro i hi
    have hil : i < n := Finset.mem_range.mp hi
    simp [noise, hlt i hil.le, hlt (i+1) hil]

theorem identify {k : ℝ} {Q : Proc Bool}
    (h : IsCovariation law (wealth k) noise Q) : Q 1 =ᵐ[law] value k := by
  apply tendstoInMeasure_ae_unique (h 1)
  apply tendstoInMeasure_of_tendsto_ae (fun _ => Measurable.of_discrete.aestronglyMeasurable)
  refine ae_of_all _ fun w => ?_
  simp only [realized]
  exact tendsto_const_nhds

theorem leftAtOne (Y : Proc Bool) (a : ℝ) (w : Bool) (h : ∀ t < 1, Y t w = a) :
    Function.leftLim (fun t => Y t w) 1 = a := by
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).symm

theorem jumpValue (k : ℝ) (w : Bool) :
    jump (wealth k) 1 w * jump noise 1 w = value k w := by
  have hv := leftAtOne (wealth k) 4 w (by
    intro t ht
    simp [wealth, cost, noise, ht])
  have hx := leftAtOne noise 0 w (by
    intro t ht
    simp [noise, ht])
  rw [jump, jump, hv, hx]
  simp [wealth, cost, noise, value]
  left
  ring

theorem different : ¬ (value 0 =ᵐ[law] value 1) := by
  intro h
  obtain ⟨w, hw⟩ := h.exists
  cases w <;> norm_num [value, coin] at hw

end CovExample

open CovExample

theorem OMA.solution : type_of% @OMA.S_mo_162254_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω m F P _ V H X I K C h
    unfold IsContinuousBracket
    simp only [samePart h]
  · intro universal
    obtain ⟨q, h⟩ := universal info law
    have h₀ := identify (h _ _ _ _ _ (admissible 0 le_rfl zero_le_one))
    have h₁ := identify (h _ _ _ _ _ (admissible 1 zero_le_one le_rfl))
    exact different (h₀.symm.trans h₁)
  · intro universal
    obtain ⟨j, h⟩ := universal info law
    have h₀ := h _ _ _ _ _ (admissible 0 le_rfl zero_le_one) 1
    have h₁ := h _ _ _ _ _ (admissible 1 zero_le_one le_rfl) 1
    apply different
    filter_upwards [h₀, h₁] with w hw hw'
    rw [← jumpValue, ← jumpValue, ← hw, ← hw']
