import OMAStatements.S_mo_69588_c2

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace OMA.S_mo_69588_c2

variable {n k : ℕ}

private theorem tol_pos (l : ℕ) : 0 < tol l := by
  unfold tol
  positivity

private theorem tol_anti : Antitone tol := by
  intro l l' h
  unfold tol
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem count_iff (J : Mat n) :
    (k : ℕ∞) ≤ solutionCount J ↔
      ∃ x : Fin k → Vec n, Function.Injective x ∧ ∀ a i, residual i (J i) (x a) = 0 := by
  have hc : (univ : Set (Fin k)).encard = k := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  unfold solutionCount
  rw [← hc]
  constructor
  · intro h
    obtain ⟨x, hx, hi⟩ := (finite_univ : (univ : Set (Fin k)).Finite).exists_injOn_of_encard_le h
    exact ⟨x, injOn_univ.mp hi, fun a => hx (mem_univ a)⟩
  · rintro ⟨x, hi, hx⟩
    exact encard_le_encard_of_injOn (f := x) (fun a _ => hx a) hi.injOn

private def admissible (m : ℕ) (x : Fin k → Vec n) : Prop :=
  ‖x‖ < (m : ℝ) ∧ ∀ a b, a ≠ b → tol m < dist (x a) (x b)

private def test (m l : ℕ) (q : Grid n k) : Set (Mat n) :=
  univ.pi (region m l q)

private theorem mem_test {J : Mat n} {m l : ℕ} {q : Grid n k} (hn : 0 < n) :
    J ∈ test m l q ↔ admissible m (points q) ∧
      ∀ i a, |residual i (J i) (points q a)| < tol l := by
  constructor
  · intro h
    have h0 := h ⟨0, hn⟩ (mem_univ _)
    exact ⟨⟨h0.1, h0.2.1⟩, fun i => (h i (mem_univ i)).2.2⟩
  · rintro ⟨h, hr⟩ i _
    exact ⟨h.1, h.2, hr i⟩

private theorem exists_scale {x : Fin k → Vec n} (hi : Function.Injective x) :
    ∃ m, admissible m x := by
  have hb : ∀ᶠ m : ℕ in atTop, ‖x‖ < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have hs : ∀ᶠ m in atTop, ∀ a b, a ≠ b → tol m < dist (x a) (x b) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hab => (hab h).elim
    exact (tol_zero.eventually_lt_const (dist_pos.mpr (hi.ne h))).mono fun _ hd _ => hd
  exact (hb.and hs).exists

private theorem rational_seq (x : Fin k → Vec n) :
    ∃ q : ℕ → Grid n k, Tendsto (fun t => points (q t)) atTop (𝓝 x) := by
  choose u _ _ hu using fun a j => Real.exists_seq_rat_strictMono_tendsto (x a j)
  exact ⟨fun t a j => u a j t,
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => hu a j⟩

private theorem cont_res (J : Mat n) (i : Fin n) (a : Fin k) :
    Continuous (fun y : Fin k → Vec n => |residual i (J i) (y a)|) := by
  unfold residual
  fun_prop

private theorem approx_test (hn : 0 < n) (J : Mat n) {x : Fin k → Vec n}
    {m : ℕ} (hm : admissible m x) (hx : ∀ a i, residual i (J i) (x a) = 0) (l : ℕ) :
    ∃ q : Grid n k, J ∈ test m l q := by
  obtain ⟨q, hq⟩ := rational_seq x
  have hp := tendsto_pi_nhds.mp hq
  have hs : ∀ᶠ t in atTop, ∀ a b, a ≠ b → tol m < dist (points (q t) a) (points (q t) b) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ hab => (hab h).elim
    exact (((hp a).dist (hp b)).eventually_const_lt (hm.2 a b h)).mono fun _ hd _ => hd
  have hr : ∀ᶠ t in atTop, ∀ i a, |residual i (J i) (points (q t) a)| < tol l := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    apply (((cont_res J i a).tendsto x).comp hq).eventually_lt_const
    simp only [hx, abs_zero]
    exact tol_pos l
  obtain ⟨t, ht, ht'⟩ := (((hq.norm.eventually_lt_const hm.1).and hs).and hr).exists
  exact ⟨q t, (mem_test hn).mpr ⟨ht, ht'⟩⟩

/- A fixed positive separation survives taking the subsequential limit.
   No nondegeneracy or isolation of the roots is required. -/
private theorem of_tests (hn : 0 < n) (J : Mat n) (m : ℕ)
    (h : ∀ l, ∃ q : Grid n k, J ∈ test m l q) : (k : ℕ∞) ≤ solutionCount J := by
  choose q hq using h
  have ht := fun l => (mem_test hn).mp (hq l)
  let y := fun l => points (q l)
  have hb : ∀ l, y l ∈ Metric.closedBall (0 : Fin k → Vec n) (m : ℝ) := by
    intro l
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ht l).1.1.le
  obtain ⟨x, _, f, hf, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hp := tendsto_pi_nhds.mp hlim
  refine (count_iff J).mpr ⟨x, ?_, ?_⟩
  · intro a b he
    by_contra hab
    have hd : tol m ≤ dist (x a) (x b) :=
      ge_of_tendsto' ((hp a).dist (hp b)) fun t => ((ht (f t)).1.2 a b hab).le
    rw [he, dist_self] at hd
    exact (tol_pos m).not_ge hd
  · intro a i
    have hz : |residual i (J i) (x a)| ≤ 0 :=
      le_of_tendsto_of_tendsto' (((cont_res J i a).tendsto x).comp hlim)
        (tol_zero.comp hf.tendsto_atTop) fun t => ((ht (f t)).2 i a).le
    exact abs_nonpos_iff.mp hz

private def trials (n k m l : ℕ) : Set (Mat n) :=
  ⋃ q : Grid n k, test m l q

private theorem tail_set (hn : 0 < n) (k : ℕ) :
    {J : Mat n | (k : ℕ∞) ≤ solutionCount J} = ⋃ m, ⋂ l, trials n k m l := by
  ext J
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, trials]
  constructor
  · intro h
    obtain ⟨x, hi, hx⟩ := (count_iff J).mp h
    obtain ⟨m, hm⟩ := exists_scale hi
    exact ⟨m, approx_test hn J hm hx⟩
  · rintro ⟨m, h⟩
    exact of_tests hn J m h

private theorem measurable_test (m l : ℕ) (q : Grid n k) : MeasurableSet (test m l q) := by
  refine MeasurableSet.pi (countable_univ) fun i _ => ?_
  have he : region m l q i =
      {r : Vec n | admissible m (points q)} ∩
        ⋂ a, {r : Vec n | |residual i r (points q a)| < tol l} := by
    ext r
    simp only [region, mem_ofPred_eq, mem_inter_iff, mem_iInter, admissible, and_assoc]
  rw [he]
  apply MeasurableSet.inter
  · by_cases h : admissible m (points q) <;> simp [h]
  · refine MeasurableSet.iInter fun a => measurableSet_lt ?_ measurable_const
    unfold residual
    fun_prop

private theorem measurable_trials (n k m l : ℕ) : MeasurableSet (trials n k m l) :=
  MeasurableSet.iUnion (measurable_test m l)

private theorem measurable_tail (hn : 0 < n) (k : ℕ) :
    MeasurableSet {J : Mat n | (k : ℕ∞) ≤ solutionCount J} := by
  rw [tail_set hn]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter (measurable_trials n k m)

private theorem mono_scale (hn : 0 < n) (k : ℕ) :
    Monotone (fun m => ⋂ l, trials n k m l) := by
  intro m m' h J hJ
  apply mem_iInter.mpr
  intro l
  obtain ⟨q, hq⟩ := mem_iUnion.mp (mem_iInter.mp hJ l)
  obtain ⟨⟨hb, hs⟩, hr⟩ := (mem_test hn).mp hq
  exact mem_iUnion.mpr ⟨q, (mem_test hn).mpr
    ⟨⟨hb.trans_le (Nat.cast_le.mpr h), fun a b hab =>
      (tol_anti h).trans_lt (hs a b hab)⟩, hr⟩⟩

private theorem anti_precision (hn : 0 < n) (k m : ℕ) :
    Antitone (trials n k m) := by
  intro l l' h J hJ
  obtain ⟨q, hq⟩ := mem_iUnion.mp hJ
  obtain ⟨ha, hr⟩ := (mem_test hn).mp hq
  exact mem_iUnion.mpr ⟨q, (mem_test hn).mpr
    ⟨ha, fun i a => (hr i a).trans_le (tol_anti h)⟩⟩

private instance rowProb (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (rowLaw n σ) := by
  unfold rowLaw
  infer_instance

private instance matrixProb (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (matrixLaw n σ) := by
  unfold matrixLaw
  infer_instance

private theorem intersection_prob (σ : ℝ) (m l : ℕ) (U : Finset (Grid n k)) :
    (matrixLaw n σ).real (⋂ q ∈ U, test m l q) =
      ∏ i : Fin n, (rowLaw n σ).real (⋂ q ∈ U, region m l q i) := by
  have he : (⋂ q ∈ U, test m l q) =
      univ.pi (fun i => ⋂ q ∈ U, region m l q i) := by
    ext J
    simp only [mem_iInter, test, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i q hq => h q hq i, fun h q hq i => h i q hq⟩
  rw [he, measureReal_def, matrixLaw, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem finite_prob (σ : ℝ) (m l : ℕ) (F : Finset (Grid n k)) :
    matrixLaw n σ (⋃ q ∈ F, test m l q) = finiteProb σ m l F := by
  have he : (matrixLaw n σ).real (⋃ q ∈ F, test m l q) =
      ∑ U ∈ F.powerset with U.Nonempty, (-1 : ℝ) ^ (U.card + 1) *
        ∏ i : Fin n, (rowLaw n σ).real (⋂ q ∈ U, region m l q i) := by
    rw [measureReal_biUnion_eq_sum_powerset (fun q _ => measurable_test m l q)]
    simp_rw [intersection_prob]
  rw [finiteProb, ← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem trials_prob (n k : ℕ) (σ : ℝ) (m l : ℕ) :
    matrixLaw n σ (trials n k m l) = ⨆ F : Finset (Grid n k), finiteProb σ m l F := by
  have hu : trials n k m l = ⋃ F : Finset (Grid n k), ⋃ q ∈ F, test m l q := by
    ext J
    simp only [trials, mem_iUnion]
    exact ⟨fun ⟨q,hq⟩ => ⟨{q}, q, Finset.mem_singleton_self q, hq⟩,
      fun ⟨_,q,_,hq⟩ => ⟨q,hq⟩⟩
  have hm : Monotone (fun F : Finset (Grid n k) => ⋃ q ∈ F, test m l q) := by
    intro F G h
    exact iUnion₂_subset fun q hq => subset_iUnion₂ (s := fun q _ => test m l q) q (h hq)
  rw [hu, hm.measure_iUnion]
  exact iSup_congr (finite_prob σ m l)

private theorem tail_prob (hn : 0 < n) (σ : ℝ) (k : ℕ) :
    matrixLaw n σ {J | (k : ℕ∞) ≤ solutionCount J} = tailFormula n σ k := by
  rw [tail_set hn, (mono_scale hn k).measure_iUnion]
  refine iSup_congr fun m => ?_
  rw [(anti_precision hn k m).measure_iInter
    (fun l => (measurable_trials n k m l).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact iInf_congr (trials_prob n k σ m)

private theorem count_series (c : ℕ∞) :
    (c : ℝ≥0∞) = ∑' k : ℕ, if ((k + 1 : ℕ) : ℕ∞) ≤ c then (1 : ℝ≥0∞) else 0 := by
  induction c using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, le_top, if_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe r =>
    simp only [ENat.toENNReal_coe, Nat.cast_le, Nat.succ_le_iff]
    rw [tsum_eq_sum (s := Finset.range r) (fun b hb => if_neg (mt Finset.mem_range.mpr hb))]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))
      (fun b hb => if_pos (Finset.mem_range.mp hb))]
    simp

private def hit (n k : ℕ) : Set (Mat n) :=
  {J | ((k + 1 : ℕ) : ℕ∞) ≤ solutionCount J}

private theorem solution_series (n : ℕ) :
    (fun J : Mat n => (solutionCount J : ℝ≥0∞)) =
      fun J => ∑' k : ℕ, (hit n k).indicator (1 : Mat n → ℝ≥0∞) J := by
  classical
  funext J
  rw [count_series]
  exact tsum_congr fun k => by simp [Set.indicator, hit]

end OMA.S_mo_69588_c2

open OMA.S_mo_69588_c2

theorem OMA.solution : type_of% @OMA.S_mo_69588_c2.main := by
  intro n hn σ
  have hm : ∀ k, Measurable ((hit n k).indicator (1 : Mat n → ℝ≥0∞)) :=
    fun k => measurable_one.indicator (measurable_tail hn (k + 1))
  refine ⟨?_, tail_prob hn σ, ?_⟩
  · rw [solution_series]
    exact Measurable.tsum hm
  · change (∫⁻ J, (fun J : Mat n => (solutionCount J : ℝ≥0∞)) J ∂matrixLaw n σ) = _
    rw [solution_series, lintegral_tsum (fun k => (hm k).aemeasurable)]
    refine tsum_congr fun k => ?_
    rw [lintegral_indicator_one (show MeasurableSet (hit n k) from measurable_tail hn (k + 1))]
    exact tail_prob hn σ (k + 1)
