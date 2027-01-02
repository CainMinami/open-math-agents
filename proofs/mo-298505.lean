import OMAStatements.S_mo_298505

/-! Independent regenerative cycles with arbitrarily long sojourns. -/
section
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology ENNReal BoundedContinuousFunction

theorem rcWin : ∃ N : ℕ → ℕ, ∀ᵐ u ∂levels, ∀ᶠ k in atTop, ∃ i < N k, k ≤ u i := by
  have lt1 (k : ℕ) : lawLevel (Iio k) < 1 := by
    have h : lawLevel {k} ≠ 0 := by
      rw [lawLevel, geometricMeasure_singleton (by norm_num [half, Subtype.ext_iff])]
      norm_num [half]
    exact (ENNReal.lt_add_right (measure_ne_top _ _) h).trans_le
      ((measure_union (by simp) (measurableSet_singleton k)).symm.trans_le prob_le_one)
  choose N hN using fun k => ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (lt1 k)).eventually_le_const
    (pos_iff_ne_zero.mpr (show (2⁻¹:ℝ≥0∞)^k ≠ 0 by simp))).exists
  have fin : ∑' k, levels (Set.pi (Finset.range (N k) : Set ℕ) fun _ => Iio k) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k, (2⁻¹:ℝ≥0∞)^k) (by simp) (ENNReal.tsum_le_tsum fun k => ?_)
    rw [levels, Measure.infinitePi_pi _ fun _ _ => .of_discrete]
    simpa using hN k
  refine ⟨N, ?_⟩
  filter_upwards [ae_eventually_notMem fin] with u hu
  filter_upwards [hu] with k hk
  simpa using hk

def rcScale (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 8*(N (k+1)+1)*rcScale N k

theorem rcPos (N : ℕ → ℕ) (k : ℕ) : 0 < rcScale N k := by
  induction k <;> simp [rcScale, *]

theorem rcMono (N : ℕ → ℕ) : StrictMono (rcScale N) :=
  strictMono_nat_of_lt_succ fun k => lt_mul_of_one_lt_left (rcPos N k) (by omega)

theorem rcBound (L : ℕ → ℕ) (ω : Sample) (t : ℝ) : 0 ≤ path L ω t ∧ path L ω t ≤ 1 := by
  unfold path
  split <;> norm_num

theorem rcInteg (L : ℕ → ℕ) (ω : Sample) (a b : ℝ) : IntervalIntegrable (path L ω) volume a b :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    ((measurable_of_countable fun n : ℕ => if ω.2 (slot L ω.1 n) then (1:ℝ) else 0).comp
      Nat.measurable_floor).aestronglyMeasurable
    (.of_forall fun x => (abs_of_nonneg (rcBound L ω x).1).trans_le (rcBound L ω x).2)

theorem rcFar (N : ℕ → ℕ) (u : Levels) (v : Labels) (k : ℕ) (event : ∃ i < N (k+1), k+1 ≤ u i) :
    1/4 ≤ |avg (path (rcScale N) (u,v)) (rcScale N (k+1) / 2) - 1/2| := by
  obtain ⟨i,hi,hui⟩ := event
  have ex : ∃ j, k+1 ≤ u j := ⟨i,hui⟩
  let j := Nat.find ex
  let a := start (rcScale N) u j
  have small : 8*a ≤ rcScale N (k+1) := by
    have h1 : a ≤ j * rcScale N k :=
      (Finset.sum_le_card_nsmul (Finset.range j) (fun l => rcScale N (u l)) _ fun l hl =>
        (rcMono N).monotone (Nat.lt_succ_iff.mp (not_le.mp (Nat.find_min ex (Finset.mem_range.mp hl))))).trans_eq
        (by simp)
    have h2 := Nat.mul_le_mul_right (rcScale N k)
      (show j ≤ N (k+1)+1 from (Nat.find_min' ex hui).trans (by omega))
    simp only [rcScale]
    linarith
  have small' : 8*(a:ℝ) ≤ rcScale N (k+1) := by exact_mod_cast small
  have pt : (0:ℝ) < rcScale N (k+1) / 2 := half_pos (Nat.cast_pos.mpr (rcPos N (k+1)))
  have ha : (a:ℝ) ≤ rcScale N (k+1) / 2 := by linarith
  have flat : EqOn (path (rcScale N) (u,v)) (fun _ => if v j then 1 else 0)
      (uIcc (a:ℝ) (rcScale N (k+1) / 2)) := by
    intro s hs
    rw [uIcc_of_le ha] at hs
    have up : ⌊s⌋₊ < start (rcScale N) u (j+1) := by
      refine (Nat.floor_lt ((Nat.cast_nonneg a).trans hs.1)).mpr (hs.2.trans_lt
        ((half_lt_self (by linarith)).trans_le (Nat.cast_le.mpr ?_)))
      exact ((rcMono N).monotone (Nat.find_spec ex)).trans (Finset.single_le_sum
        (f := fun l => rcScale N (u l)) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ j))
    have hm : StrictMono (start (rcScale N) u) := strictMono_nat_of_lt_succ fun j => by
      simp [start, Finset.sum_range_succ, rcPos]
    have lo : a ≤ ⌊s⌋₊ := Nat.le_floor hs.1
    have : slot (rcScale N) u ⌊s⌋₊ = j := by
      rw [slot, Nat.findGreatest_eq_iff]
      exact ⟨(hm.id_le _).trans lo, fun _ => lo, fun b hb _ h => up.not_ge ((hm.monotone hb).trans h)⟩
    simp [path, this]
  have j0 : 0 ≤ ∫ s in (0:ℝ)..a, path (rcScale N) (u,v) s :=
    intervalIntegral.integral_nonneg (Nat.cast_nonneg _) fun s _ => (rcBound _ _ _).1
  have j1 : ∫ s in (0:ℝ)..a, path (rcScale N) (u,v) s ≤ a :=
    (intervalIntegral.integral_mono_on (Nat.cast_nonneg _) (rcInteg _ _ _ _) intervalIntegrable_const
      fun s _ => (rcBound _ _ _).2).trans_eq (by simp)
  rw [avg, ← intervalIntegral.integral_add_adjacent_intervals (rcInteg _ _ 0 a) (rcInteg _ _ a _),
    intervalIntegral.integral_congr flat, intervalIntegral.integral_const, smul_eq_mul, le_abs]
  split_ifs
  · left; rw [le_sub_iff_add_le, le_div_iff₀ pt]; linarith
  · right; rw [neg_sub, le_sub_comm, div_le_iff₀ pt]; linarith

theorem rcMeas (L : ℕ → ℕ) (t : ℝ) : Measurable (fun ω => path L ω t) := by
  have hs : Measurable (fun u => slot L u ⌊t⌋₊) :=
    measurable_findGreatest fun j _ => measurableSet_le (by unfold start; fun_prop) measurable_const
  exact (measurable_of_countable fun b : Bool => if b then (1:ℝ) else 0).comp <|
    (measurable_from_prod_countable_left fun k => measurable_pi_apply k :
      Measurable fun p : Labels × ℕ => p.1 p.2).comp <| measurable_snd.prodMk <| hs.comp measurable_fst

theorem rcMean (L : ℕ → ℕ) (f : ℝ →ᵇ ℝ) (t : ℝ) : (∫ ω, f (path L ω t) ∂samples) = (f 0+f 1)/2 := by
  rw [samples, integral_prod]
  · have inner (u : Levels) : (∫ v, f (path L (u,v) t) ∂labels) = (f 0+f 1)/2 := by
      have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => lawLabel) (slot L u ⌊t⌋₊)
      refine (integral_map (f := fun b : Bool => f (if b then 1 else 0)) mp.measurable.aemeasurable
        .of_discrete).symm.trans ?_
      rw [labels, mp.map_eq, lawLabel, integral_bernoulliMeasure]
      simp [half]
      ring
    simp [inner]
  · exact .of_bound ((map_continuous f).measurable.comp (rcMeas L t)).aestronglyMeasurable _
      (.of_forall fun _ => f.norm_coe_le_norm _)

theorem OMA.solution : type_of% @OMA.S_mo_298505.main := by
  obtain ⟨N,hN⟩ := rcWin
  refine ⟨rcScale N, rcMono N, rcPos N, fun f => ⟨rcMean _ f, tendsto_const_nhds.congr' <|
      (eventually_ne_atTop 0).mono fun x hx => by simp [avg, rcMean]; field_simp⟩,
    .ofNormedAddCommGroup (fun x => Real.sin (Real.pi/2*x)) (by fun_prop) 1 fun _ => Real.abs_sin_le_one _,
    by simp, by simp, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with ω hw h
  simp [path, apply_ite] at h
  have := ge_of_tendsto ((h.comp ((tendsto_natCast_atTop_atTop.comp ((rcMono N).tendsto_atTop.comp
    (tendsto_add_atTop_nat 1))).atTop_div_const two_pos)).sub_const (1/2)).abs
    (((tendsto_add_atTop_nat 1).eventually hw).mono fun k hk => rcFar N ω.1 ω.2 k hk)
  norm_num at this
end
