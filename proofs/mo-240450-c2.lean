import OMAStatements.S_mo_240450_c2

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_240450_c2

namespace PilotEstimate
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n : ℕ}

local instance sampleProb (r : ℕ) : IsProbabilityMeasure (sample μ r) := by
  unfold sample
  infer_instance

lemma measurable_radius : Measurable (radius (m := m)) := by
  have h (s : Finset (Fin m)) :
      Measurable (fun x : Fin m → ℝ => s.sup (fun i => ⌈|x i|⌉₊)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sup_insert]
      exact ((measurable_pi_apply a).abs.nat_ceil).sup ih
  exact (h Finset.univ).add measurable_const

-- Every insufficient band containing the pilot gives a nested sample box.
lemma coverage {p : ℝ} (hp : 0 < p) :
    sample μ m {x | μ.real (band (radius x)) < p} ≤ ENNReal.ofReal (p ^ m) := by
  let B := {k : ℕ // μ.real (band k) < p}
  let box := fun k : B => Set.univ.pi (fun _ : Fin m => band k.val)
  have mono : Monotone box := by
    intro i j hij x hx a ha
    have h : (i.val : ℝ) ≤ j.val := Nat.cast_le.mpr hij
    exact Icc_subset_Icc (neg_le_neg h) h (hx a ha)
  have hd : Directed (· ⊆ ·) box := by
    intro i j
    rcases le_total i j with h | h
    · exact ⟨j, mono h, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, mono h⟩
  refine le_trans (measure_mono (t := ⋃ k, box k) ?_) ?_
  · intro x hx
    refine mem_iUnion.mpr ⟨⟨radius x, hx⟩, ?_⟩
    intro i _
    apply abs_le.mp
    refine (Nat.le_ceil |x i|).trans (Nat.cast_le.mpr ?_)
    exact (Finset.le_sup (f := fun j => ⌈|x j|⌉₊) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  rw [hd.measure_iUnion]
  apply iSup_le
  intro k
  unfold sample box
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow hp.le]
  exact pow_le_pow_left' ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp.le).mpr
    k.property.le) _

lemma trimMeas (k : ℕ) : Measurable (trimmed k) :=
  measurable_id.indicator measurableSet_Icc

lemma accuracy (hn : 0 < n) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    sample μ n {y | t * (k : ℝ) ≤ |estimate k y - ∫ u, trimmed k u ∂μ|} ≤
      ENNReal.ofReal (1 / (n * t ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb (u : ℝ) : |trimmed k u| ≤ (k : ℝ) := by
    by_cases hu : u ∈ band k
    · simpa [trimmed, hu] using (abs_le.mpr hu : |u| ≤ (k : ℝ))
    · simp [trimmed, hu]
  have hl : MemLp (trimmed k) 2 μ :=
    MemLp.of_bound (trimMeas k).aestronglyMeasurable k
      (Filter.Eventually.of_forall fun u => by simpa using hb u)
  let F := fun (i : Fin n) (y : Fin n → ℝ) => trimmed k (y i)
  let S := fun y => ∑ i, F i y
  have hF (i : Fin n) : MemLp (F i) 2 (sample μ n) :=
    hl.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hS : MemLp S 2 (sample μ n) := memLp_finsetSum _ (f := F) fun i _ => hF i
  have he (i : Fin n) : (∫ y, F i y ∂sample μ n) = ∫ u, trimmed k u ∂μ := by
    have h := measurePreserving_eval (fun _ : Fin n => μ) i
    exact (integral_map h.measurable.aemeasurable
      (trimMeas k).aestronglyMeasurable).symm.trans (by unfold sample; rw [h.map_eq])
  have hmean : (∫ y, S y ∂sample μ n) = n * ∫ u, trimmed k u ∂μ := by
    unfold S
    rw [integral_finsetSum _ (f := F) (fun i _ => (hF i).integrable (by norm_num))]
    simp [he]
  have hv : variance (trimmed k) μ ≤ (k : ℝ) ^ 2 := by
    have h := variance_le_sq_of_bounded (μ := μ) (a := -(k : ℝ)) (b := (k : ℝ))
      (Filter.Eventually.of_forall fun u => abs_le.mp (hb u)) (trimMeas k).aemeasurable
    convert h using 2
    ring
  have hvar : variance S (sample μ n) ≤ n * (k : ℝ) ^ 2 := by
    have h := variance_sum_pi (Ω := fun _ : Fin n => ℝ) (μ := fun _ => μ)
      (X := fun _ => trimmed k) (fun _ => hl)
    have eq : S = ∑ i, F i := by ext y; simp [S]
    rw [eq]
    refine h.trans_le ?_
    simpa using mul_le_mul_of_nonneg_left hv hn'.le
  refine le_trans (measure_mono ?_) ((meas_ge_le_variance_div_sq hS
    (show 0 < t * k * n by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro y hy
    change t * k ≤ |S y / n - ∫ u, trimmed k u ∂μ| at hy
    change t * k * n ≤ |S y - ∫ z, S z ∂sample μ n|
    have e (a : ℝ) : S y / n - a = (S y - n * a) / n := by field_simp
    rw [e, abs_div, abs_of_pos hn'] at hy
    rw [hmean]
    exact (le_div_iff₀ hn').mp hy
  · refine (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans ?_
    apply le_of_eq
    field_simp

end PilotEstimate

open PilotEstimate

theorem OMA.solution : type_of% @OMA.S_mo_240450_c2.main := by
  intro μ hμ m n _hm hn p t hp _hp1 ht
  let : IsProbabilityMeasure (sample μ m) := sampleProb μ m
  let : IsProbabilityMeasure (sample μ n) := sampleProb μ n
  let bad := {x : Fin m → ℝ | μ.real (band (radius x)) < p}
  let err := fun k : ℕ => {y : Fin n → ℝ |
    t * (k : ℝ) ≤ |estimate k y - ∫ u, trimmed k u ∂μ|}
  let E := {z : (Fin m → ℝ) × (Fin n → ℝ) | z.2 ∈ err (radius z.1)}
  have hE : MeasurableSet E := by
    have eq : E = ⋃ k : ℕ, {x : Fin m → ℝ | radius x = k} ×ˢ err k := by
      ext z
      simp [E]
    rw [eq]
    apply MeasurableSet.iUnion
    intro k
    apply MeasurableSet.prod (measurable_radius (m := m) (measurableSet_singleton k))
    have hest : Measurable (estimate (n := n) k) := by
      unfold estimate
      exact (Finset.measurable_fun_sum _ fun i _ =>
        (trimMeas k).comp (measurable_pi_apply i)).div_const _
    exact measurableSet_le measurable_const (hest.sub measurable_const).abs
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono (t := (bad ×ˢ Set.univ) ∪ E) ?_)
    ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · intro z hz
    exact hz.imp_left fun h => ⟨h, Set.mem_univ _⟩
  · rw [Measure.prod_prod, measure_univ, mul_one]
    exact coverage μ hp
  · rw [Measure.prod_apply hE]
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (1 / (n * t ^ 2))) ?_) ?_
    · intro x
      exact accuracy μ hn (k := radius x) (Nat.succ_pos _) ht
    · rw [lintegral_const, measure_univ, mul_one]
