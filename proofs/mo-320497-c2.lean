import OMAStatements.S_mo_320497_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BallCLT

variable {G : Type} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- 无限均匀乘积的前 n 个坐标在有限直幂上均匀分布。 -/
lemma uniformProjection (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype G).toMeasure)).map
      (fun ω (i : Fin n) => ω i.val) = (PMF.uniformOfFintype (Fin n → G)).toMeasure := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (Fin.val_injective (n := n)),
    Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.pi_singleton]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.inv_pow]

variable [Nontrivial G] [MetricSpace G]

lemma positiveVariance :
    0 < variance (fun x : G => dist 1 x) (PMF.uniformOfFintype G).toMeasure := by
  let U := (PMF.uniformOfFintype G).toMeasure
  let f : G → ℝ := fun x => dist 1 x
  have hf : Measurable f := measurable_of_countable f
  obtain ⟨b, hb⟩ := (Set.finite_range (fun x => ‖f x‖)).bddAbove
  have hL : MemLp f 2 U := MemLp.of_bound hf.aestronglyMeasurable b
    (Eventually.of_forall fun x => hb (Set.mem_range_self x))
  refine lt_of_le_of_ne (variance_nonneg f U) ?_
  intro he
  have ha := ae_eq_integral_of_variance_eq_zero hL he.symm
  have hall (x : G) : f x = ∫ z, f z ∂U := by
    by_contra h
    have hz : U {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr h) (ae_iff.mp ha)
    simp [U, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply] at hz
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact (dist_pos.mpr hx.symm).ne' (by simpa [f] using (hall x).trans (hall 1).symm)

lemma limit (t : ℝ) :
    let U := (PMF.uniformOfFintype G).toMeasure
    let f : G → ℝ := fun x => dist 1 x
    let P := Measure.infinitePi (fun _ : ℕ => U)
    Tendsto (fun n : ℕ => P.real {ω | (Real.sqrt n)⁻¹ *
      ((∑ k ∈ Finset.range n, f (ω k)) - n * ∫ x, f x ∂U) ≤ t})
      atTop (𝓝 ((gaussianReal 0 (variance f U).toNNReal).real (Set.Iic t))) := by
  intro U f P
  let X : ℕ → (ℕ → G) → ℝ := fun i ω => f (ω i)
  have hf : Measurable f := measurable_of_countable f
  have hi : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => U) (X := fun _ => f) (fun _ => hf)
  have hd (i : ℕ) : IdentDistrib (X i) f P U := by
    have he : IdentDistrib (fun ω : ℕ → G => ω i) id P U :=
      ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
        rw [Measure.map_id]; exact Measure.infinitePi_map_eval (fun _ : ℕ => U) i⟩
    exact he.comp hf
  obtain ⟨b, hb⟩ := (Set.finite_range (fun x => ‖f x‖)).bddAbove
  have hL : MemLp f 2 U := MemLp.of_bound hf.aestronglyMeasurable b
    (Eventually.of_forall fun x => hb (Set.mem_range_self x))
  have hc := tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id
    ((hd 0).memLp_iff.mpr hL) hi (fun i => (hd i).trans (hd 0).symm)
  rw [(hd 0).variance_eq, (hd 0).integral_eq] at hc
  let γ := gaussianReal 0 (variance f U).toNNReal
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal
    (ne_of_gt (Real.toNNReal_pos.mpr (positiveVariance (G := G))))
  have hbd : (γ.map id) (frontier (Set.Iic t)) = 0 := by
    rw [Measure.map_id, frontier_Iic, measure_singleton]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hc.tendsto hbd
  change Tendsto (fun n : ℕ => (P.map (fun ω => (Real.sqrt n)⁻¹ *
    ((∑ k ∈ Finset.range n, X k ω) - n * ∫ x, f x ∂U))) (Set.Iic t))
    atTop (𝓝 ((γ.map id) (Set.Iic t))) at ht
  rw [Measure.map_id] at ht
  refine ((ENNReal.tendsto_toReal (measure_ne_top γ _)).comp ht).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Measure.map_apply_of_aemeasurable
    (hc.forall_aemeasurable n) measurableSet_Iic]
  rfl

end BallCLT

theorem OMA.solution : type_of% @OMA.S_mo_320497_c2.main := by
  classical
  intro G _ _ _ _ _ _ hinv U m v
  refine ⟨BallCLT.positiveVariance, ?_⟩
  intro c t
  refine (BallCLT.limit (G := G) t).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let P := Measure.infinitePi (fun _ : ℕ => U)
  let proj : (ℕ → G) → Fin n → G := fun ω i => ω i.val
  let r := (n : ℝ) * m + Real.sqrt n * t
  let B : Set (Fin n → G) := {y | ∑ i, dist (1 : G) (y i) ≤ r}
  let C : Set (Fin n → G) := {y | ∑ i, dist (c n i) (y i) ≤ r}
  have hcard : Nat.card B = Nat.card C := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.mulLeft (c n)) ?_
    intro y
    change (∑ i, dist (1 : G) (y i) ≤ r) ↔ (∑ i, dist (c n i) (c n i * y i) ≤ r)
    have h (i : Fin n) : dist (c n i) (c n i * y i) = dist 1 (y i) := by
      simpa using hinv (c n i) 1 (y i)
    simp only [h]
  have he : {ω : ℕ → G | (Real.sqrt n)⁻¹ *
      ((∑ k ∈ Finset.range n, dist (1 : G) (ω k)) - n * m) ≤ t} = proj ⁻¹' B := by
    ext ω
    change (Real.sqrt n)⁻¹ * ((∑ k ∈ Finset.range n, dist (1 : G) (ω k)) - n * m) ≤ t ↔
      (∑ i : Fin n, dist (1 : G) (ω i.val)) ≤ r
    rw [Fin.sum_univ_eq_sum_range (fun k => dist (1 : G) (ω k)),
      inv_mul_le_iff₀ (show 0 < Real.sqrt n by positivity), sub_le_iff_le_add, add_comm]
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hp : Measurable proj := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  change P.real {ω | (Real.sqrt n)⁻¹ *
      ((∑ k ∈ Finset.range n, dist (1 : G) (ω k)) - n * m) ≤ t} =
    (Nat.card C : ℝ) / (Fintype.card G : ℝ) ^ n
  rw [Measure.real, he, ← Measure.map_apply hp hB, show P.map proj = _ from
    BallCLT.uniformProjection (G := G) n, ← hcard]
  let : Fintype B := Fintype.ofFinite B
  rw [PMF.toMeasure_uniformOfFintype_apply B hB, Nat.card_eq_fintype_card]
  simp [ENNReal.toReal_div]
