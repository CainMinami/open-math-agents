import OMAStatements.S_mo_185157_c2

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
open OMA.S_mo_185157_c2

namespace SumConcentration

noncomputable section

variable {p : ℝ}

lemma weight_bounds (hp : 0 < p) (j : Label p) : 0 ≤ weight p j ∧ weight p j ≤ p := by
  have h₁ : (countFull p : ℝ) * p ≤ 1 := by
    apply (le_div_iff₀ hp).mp
    rw [one_div]
    exact Nat.floor_le (inv_pos.mpr hp).le
  have h₂ : 1 < ((countFull p : ℝ) + 1) * p := by
    apply (div_lt_iff₀ hp).mp
    rw [one_div]
    exact Nat.lt_floor_add_one _
  unfold weight
  split
  · constructor <;> linarith
  · exact ⟨hp.le, le_rfl⟩

def lottery (p : ℝ) : Measure (Label p) :=
  ∑ j, ENNReal.ofReal (weight p j) • Measure.dirac j

lemma lottery_atom (p : ℝ) (j : Label p) :
    lottery p {j} = ENNReal.ofReal (weight p j) := by
  classical
  simp [lottery, Measure.finsetSum_apply, Measure.smul_apply,
    Set.indicator_apply]

lemma lottery_prob (hp : 0 < p) : IsProbabilityMeasure (lottery p) := by
  constructor
  have h : ∑ j, weight p j = 1 := by
    rw [Fin.sum_univ_succ]
    simp [weight]
  calc
    lottery p Set.univ = ∑ j, lottery p {j} := by rw [sum_measure_singleton, Finset.coe_univ]
    _ = 1 := by
      simp_rw [lottery_atom]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (weight_bounds hp j).1), h,
        ENNReal.ofReal_one]

variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]

def placed (p : ℝ) (a : Label p ↪ E) : Measure E := (lottery p).map a

omit [MeasurableSingletonClass E] in
lemma placed_prob (hp : 0 < p) (a : Label p ↪ E) : IsProbabilityMeasure (placed p a) := by
  let := lottery_prob hp
  exact Measure.isProbabilityMeasure_map (measurable_of_countable a).aemeasurable

lemma placed_mode (hp : 0 < p) (hp' : p ≤ 1) (a : Label p ↪ E) :
    (⨆ x : E, placed p a {x}) = ENNReal.ofReal p := by
  have ha (j : Label p) : placed p a {a j} = ENNReal.ofReal (weight p j) := by
    rw [placed, Measure.map_apply (measurable_of_countable a) (measurableSet_singleton _),
      show a ⁻¹' {a j} = {j} by ext z; simp, lottery_atom]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hx
      rw [ha]
      exact ENNReal.ofReal_le_ofReal (weight_bounds hp j).2
    · have he : a ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun j hj ↦ hx ⟨j, hj⟩
      rw [placed, Measure.map_apply (measurable_of_countable a) (measurableSet_singleton _), he,
        measure_empty]
      exact bot_le
  · have hk : 1 ≤ countFull p := by
      apply (Nat.one_le_floor_iff _).mpr
      rw [← one_div]
      exact (le_div_iff₀ hp).mpr (by simpa using hp')
    let j : Fin (countFull p) := ⟨0, hk⟩
    refine le_iSup_of_le (a j.succ) ?_
    rw [ha]
    simp [weight]

/- 每个正水平集有限，所以删去任意有限多个点后，仍有最大值点。 -/
omit [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma next_point [Infinite E] (f : E → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfin : ∀ t : ℝ, 0 < t → Set.Finite {x | t ≤ f x}) (s : Finset E) :
    ∃ y ∉ s, ∀ x ∉ s, f x ≤ f y := by
  classical
  by_cases h : ∃ x ∉ s, 0 < f x
  · obtain ⟨x, hx, hpos⟩ := h
    let u := (hfin _ hpos).toFinset \ s
    have hu : ∀ z, z ∈ u ↔ f x ≤ f z ∧ z ∉ s := by simp [u]
    obtain ⟨y, hy, hm⟩ := u.exists_max_image f ⟨x, (hu x).2 ⟨le_rfl, hx⟩⟩
    refine ⟨y, ((hu y).1 hy).2, fun z hz ↦ ?_⟩
    rcases le_total (f x) (f z) with hle|hle
    · exact hm z ((hu z).2 ⟨hle, hz⟩)
    · exact hle.trans ((hu y).1 hy).1
  · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset s
    exact ⟨y, hy, fun x hx ↦ (le_of_not_gt fun hpos ↦ h ⟨x, hx, hpos⟩).trans (hf y)⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma top_points [Infinite E] (f : E → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfin : ∀ t : ℝ, 0 < t → Set.Finite {x | t ≤ f x}) (k : ℕ) :
    ∃ s : Finset E, s.card = k ∧ ∀ x ∈ s, ∀ y ∉ s, f y ≤ f x := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hmax⟩ := ih
    obtain ⟨a, ha, hm⟩ := next_point f hf hfin s
    refine ⟨insert a s, by rw [Finset.card_insert_of_notMem ha, hs], ?_⟩
    intro x hx y hy
    have hy' : y ∉ s := fun h ↦ hy (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm _ hy'
    · exact hmax _ hx _ hy'

/- 用余量所在点的函数值作阈值，阈值以上的每一项至多获得 p 的质量。 -/
lemma improve [Infinite E] (μ : Measure E) [IsProbabilityMeasure μ] (hp : 0 < p)
    (hμ : ∀ x, μ {x} ≤ ENNReal.ofReal p) (f : E → ℝ) (hm : Measurable f)
    (hi : Integrable f μ) (hf : ∀ x, 0 ≤ f x)
    (hfin : ∀ t : ℝ, 0 < t → Set.Finite {x | t ≤ f x}) :
    ∃ a : Label p ↪ E, (∫ x, f x ∂μ) ≤ ∫ x, f x ∂placed p a := by
  classical
  obtain ⟨s, hs, hmax⟩ := top_points f hf hfin (countFull p)
  obtain ⟨y, hy, hnext⟩ := next_point f hf hfin s
  let e := (Finset.equivFinOfCardEq hs).symm
  let b : Fin (countFull p) → E := fun i ↦ (e i).val
  have hb : Injective b := Subtype.val_injective.comp e.injective
  have hyb : y ∉ Set.range b := by
    rintro ⟨i, rfl⟩
    exact hy (e i).property
  let a : Label p ↪ E := ⟨Fin.cons y b, Fin.cons_injective_iff.mpr ⟨hyb, hb⟩⟩
  refine ⟨a, ?_⟩
  let g : E → ℝ := fun x ↦ f x - f y
  have hg : Integrable g μ := hi.sub (integrable_const _)
  have hms : MeasurableSet (s : Set E) := s.measurableSet
  have hcut : (∫ x, g x ∂μ) ≤ ∫ x in (s : Set E), g x ∂μ := by
    rw [← integral_indicator hms]
    apply integral_mono hg (hg.indicator hms)
    intro x
    by_cases hx : x ∈ (s : Set E)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact sub_nonpos.mpr (hnext x hx)
  have hupper : (∫ x, f x ∂μ) - f y ≤ ∑ x ∈ s, p * (f x - f y) := by
    rw [setIntegral_finset s hg.integrableOn] at hcut
    unfold g at hcut
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hcut
    refine hcut.trans (Finset.sum_le_sum fun x hx ↦ ?_)
    have hxμ : μ.real {x} ≤ p := by
      simpa [measureReal_def, ENNReal.toReal_ofReal hp.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ x)
    exact mul_le_mul_of_nonneg_right hxμ (sub_nonneg.mpr (hmax _ hx _ hy))
  have he : ∑ i, f (b i) = ∑ x ∈ s, f x :=
    (e.sum_comp (fun x ↦ f x.val)).trans (Finset.sum_finset_coe f s)
  let := lottery_prob hp
  rw [placed, integral_map (measurable_of_countable a).aemeasurable hm.aestronglyMeasurable,
    integral_fintype (μ := lottery p) Integrable.of_finite]
  have hmass (j : Label p) : (lottery p).real {j} = weight p j := by
    rw [measureReal_def, lottery_atom, ENNReal.toReal_ofReal (weight_bounds hp j).1]
  simp_rw [hmass, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [a, Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, weight, if_true,
    Fin.succ_ne_zero, if_false, ← Finset.mul_sum, he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs] at hupper
  linarith

variable {n : ℕ}

section Refresh

omit [MeasurableSingletonClass E]

def refresh (i : Fin n) (u : E × (Fin n → E)) : Fin n → E := update u.2 i u.1

lemma refresh_meas (i : Fin n) : Measurable (refresh (E := E) i) :=
  measurable_update'.comp measurable_swap

lemma update_prob (q : Fin n → Measure E) [∀ j, IsProbabilityMeasure (q j)]
    (i : Fin n) (ν : Measure E) [IsProbabilityMeasure ν] :
    ∀ j, IsProbabilityMeasure (update q i ν j) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [update_self]
    infer_instance
  · rw [update_of_ne h]
    infer_instance

/- 加入一个独立的新样本，并只替换第 i 个坐标，得到的仍是乘积律。 -/
lemma refresh_law (q : Fin n → Measure E) [∀ j, IsProbabilityMeasure (q j)]
    (i : Fin n) (ν : Measure E) [IsProbabilityMeasure ν] :
    Measure.pi (update q i ν) = (ν.prod (Measure.pi q)).map (refresh i) := by
  have := update_prob q i ν
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : refresh i ⁻¹' Set.univ.pi s = s i ×ˢ Set.univ.pi (update s i Set.univ) := by
    ext u
    simp only [Set.mem_preimage, refresh, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨hi, h⟩ j
      by_cases hj : j = i
      · simpa [hj] using hi
      · simpa [hj] using h j
  rw [Measure.map_apply (refresh_meas i) (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ update q i ν j (s j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Finset.ne_of_mem_erase hj]

lemma section_formula (q : Fin n → Measure E) [∀ j, IsProbabilityMeasure (q j)]
    (i : Fin n) (ν : Measure E) [IsProbabilityMeasure ν]
    {S : Set (Fin n → E)} (hs : MeasurableSet S) :
    (Measure.pi (update q i ν)).real S =
      ∫ x, (Measure.pi q).real {v | update v i x ∈ S} ∂ν := by
  have h := (refresh_meas i) hs
  rw [measureReal_def, refresh_law, Measure.map_apply (refresh_meas i) hs, Measure.prod_apply h,
    ← integral_toReal (measurable_measure_prodMk_left h).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

variable [AddCommGroup E] {z : E} {S : Set (Fin n → E)}

omit [MeasurableSpace E] in
lemma same_value (hsub : S ⊆ {v | ∑ j, v j = z}) (i : Fin n)
    {v : Fin n → E} {x y : E} (hx : update v i x ∈ S) (hy : update v i y ∈ S) : x = y := by
  have he : ∑ j, update v i x j = ∑ j, update v i y j :=
    (show ∑ j, update v i x j = z from hsub hx).trans (hsub hy).symm
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_update_of_mem (Finset.mem_univ i)] at he
  exact add_right_cancel he

lemma section_finite (q : Fin n → Measure E) [∀ j, IsProbabilityMeasure (q j)]
    (i : Fin n) (hs : MeasurableSet S) (hsub : S ⊆ {v | ∑ j, v j = z}) (t : ℝ) (ht : 0 < t) :
    Set.Finite {x | t ≤ (Measure.pi q).real {v | update v i x ∈ S}} := by
  let A : E → Set (Fin n → E) := fun x ↦ {v | update v i x ∈ S}
  have hm : ∀ x, MeasurableSet (A x) := fun _ ↦ measurable_update_left hs
  have hd : Pairwise (fun x y ↦ Disjoint (A x) (A y)) := by
    exact fun _ _ h ↦ Set.disjoint_left.mpr fun _ hx hy ↦ h (same_value hsub i hx hy)
  refine (Measure.finite_const_le_meas_of_disjoint_iUnion (Measure.pi q)
    (ENNReal.ofReal_pos.mpr ht) hm hd (measure_ne_top _ _)).subset ?_
  intro x hx
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hx

lemma no_atom (q : Fin n → Measure E) [∀ j, IsProbabilityMeasure (q j)]
    (i : Fin n) (hi : ∀ x, q i {x} = 0) (hs : MeasurableSet S)
    (hsub : S ⊆ {v | ∑ j, v j = z}) : Measure.pi q S = 0 := by
  let _ : NullSingletonClass (q i) := ⟨hi⟩
  have h := refresh_law q i (q i)
  rw [update_eq_self] at h
  rw [h, Measure.map_apply (refresh_meas i) hs, Measure.prod_apply_symm ((refresh_meas i) hs)]
  have hz (v : Fin n → E) : q i ((fun x ↦ (x, v)) ⁻¹' (refresh i ⁻¹' S)) = 0 := by
    apply Set.Subsingleton.measure_zero
    exact fun _ hx _ hy ↦ same_value hsub i hx hy
  simp_rw [hz]
  simp

end Refresh

lemma improve_one [AddCommGroup E] [Infinite E] (q : Fin n → Measure E)
    [∀ j, IsProbabilityMeasure (q j)] (i : Fin n) (hp : 0 < p)
    (hqi : ∀ x, q i {x} ≤ ENNReal.ofReal p)
    {S : Set (Fin n → E)} {z : E} (hs : MeasurableSet S) (hsub : S ⊆ {v | ∑ j, v j = z}) :
    ∃ a : Label p ↪ E, Measure.pi q S ≤ Measure.pi (update q i (placed p a)) S := by
  let f : E → ℝ := fun x ↦ (Measure.pi q).real {v | update v i x ∈ S}
  have hm : Measurable f :=
    (measurable_measure_prodMk_left (ν := Measure.pi q) ((refresh_meas i) hs)).ennreal_toReal
  have hi : Integrable f (q i) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from measureReal_nonneg)]
    exact measureReal_le_one
  obtain ⟨a, ha⟩ := improve (q i) hp hqi f hm hi (fun _ ↦ measureReal_nonneg)
    (section_finite q i hs hsub)
  have := placed_prob hp a
  have := update_prob q i (placed p a)
  refine ⟨a, (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_⟩
  have he := section_formula q i (q i) hs
  rw [update_eq_self] at he
  exact he.le.trans (ha.trans (section_formula q i (placed p a) hs).ge)

variable {p : Fin n → ℝ}

/- 在已经处理的坐标上记录新的有限分布，未处理的坐标保持不变。 -/
lemma improve_all [AddCommGroup E] [Infinite E] (q : Fin n → Measure E)
    [hq : ∀ j, IsProbabilityMeasure (q j)] (hp : ∀ i, 0 < p i)
    (hcap : ∀ i x, q i {x} ≤ ENNReal.ofReal (p i))
    {S : Set (Fin n → E)} {z : E} (hs : MeasurableSet S) (hsub : S ⊆ {v | ∑ j, v j = z}) :
    ∃ a : ∀ i, Label (p i) ↪ E,
      Measure.pi q S ≤ Measure.pi (fun i ↦ placed (p i) (a i)) S := by
  classical
  have step (t : Finset (Fin n)) : ∃ r : Fin n → Measure E,
      (∀ i, IsProbabilityMeasure (r i)) ∧ Measure.pi q S ≤ Measure.pi r S ∧
      (∀ i ∈ t, ∃ a : Label (p i) ↪ E, r i = placed (p i) a) ∧
      (∀ i ∉ t, r i = q i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨q, hq, le_rfl, by simp, by simp⟩
    | @insert i t hit ih =>
      obtain ⟨r, hr, hle, hdone, hrest⟩ := ih
      obtain ⟨a, ha⟩ := improve_one r i (hp i) (by rw [hrest i hit]; exact hcap i) hs hsub
      have := placed_prob (hp i) a
      refine ⟨update r i (placed (p i) a), update_prob r i _, hle.trans ha, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨a, update_self ..⟩
        · have hji : j ≠ i := fun h ↦ hit (h ▸ hj)
          rw [update_of_ne hji]
          exact hdone j hj
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [update_of_ne hj.1, hrest j hj.2]
  obtain ⟨r, _, hle, hdone, _⟩ := step Finset.univ
  choose a ha using fun i ↦ hdone i (Finset.mem_univ i)
  exact ⟨a, (funext ha : r = fun i ↦ placed (p i) (a i)) ▸ hle⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma projection [AddCommGroup E] [Module ℝ E] (a : ∀ i, Label (p i) ↪ E)
    {T : Finset (Row p)} {z : E} (h : ∀ r ∈ T, ∑ i, a i (r i) = z) : Feasible p T := by
  classical
  let D := (i : Fin n) × {jk : Label (p i) × Label (p i) // jk.1 ≠ jk.2}
  let d : D → E := fun t ↦ a t.1 t.2.val.1 - a t.1 t.2.val.2
  have hd : ∀ t, d t ≠ 0 :=
    fun t ↦ sub_ne_zero.mpr ((a t.1).injective.ne t.2.property)
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  have hinj (i : Fin n) : Injective (fun j ↦ L (a i j)) := by
    intro j k he
    by_contra hjk
    apply hL ⟨i, ⟨(j,k), hjk⟩⟩
    change L (a i j - a i k) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  refine ⟨fun i ↦ ⟨_, hinj i⟩, L z, fun r hr ↦ ?_⟩
  change ∑ i, L (a i (r i)) = L z
  rw [← map_sum, h r hr]

lemma row_mass (hp : ∀ i, 0 < p i) (T : Finset (Row p)) :
    Measure.pi (fun i ↦ lottery (p i)) (T : Set (Row p)) =
      ∑ r ∈ T, ∏ i, ENNReal.ofReal (weight (p i) (r i)) := by
  have hprob : ∀ i, IsProbabilityMeasure (lottery (p i)) := fun i ↦ lottery_prob (hp i)
  rw [← sum_measure_singleton]
  simp_rw [Measure.pi_singleton, lottery_atom]

omit [MeasurableSingletonClass E] in
lemma placed_pi (hp : ∀ i, 0 < p i) (a : ∀ i, Label (p i) ↪ E)
    {S : Set (Fin n → E)} (hs : MeasurableSet S) :
    Measure.pi (fun i ↦ placed (p i) (a i)) S =
      Measure.pi (fun i ↦ lottery (p i)) {r | (fun i ↦ a i (r i)) ∈ S} := by
  have hprob : ∀ i, IsProbabilityMeasure (lottery (p i)) := fun i ↦ lottery_prob (hp i)
  have hprob' : ∀ i, IsProbabilityMeasure ((lottery (p i)).map (a i)) :=
    fun i ↦ placed_prob (hp i) (a i)
  have hmap := Measure.pi_map_pi (μ := fun i ↦ lottery (p i)) (f := fun i ↦ a i)
    (fun i ↦ (measurable_of_countable _).aemeasurable)
  rw [← show (Measure.pi fun i ↦ lottery (p i)).map (fun r i ↦ a i (r i)) =
      Measure.pi (fun i ↦ placed (p i) (a i)) from hmap,
    Measure.map_apply (measurable_of_countable _) hs]
  rfl

lemma positive_bound [AddCommGroup E] [Module ℝ E] [Infinite E] (q : Fin n → Measure E)
    [∀ j, IsProbabilityMeasure (q j)] (hp : ∀ i, 0 < p i)
    (hcap : ∀ i x, q i {x} ≤ ENNReal.ofReal (p i))
    {S : Set (Fin n → E)} {z : E} (hs : MeasurableSet S) (hsub : S ⊆ {v | ∑ j, v j = z}) :
    Measure.pi q S ≤ bound p := by
  classical
  obtain ⟨a, ha⟩ := improve_all q hp hcap hs hsub
  let T := Finset.univ.filter fun r : Row p ↦ (fun i ↦ a i (r i)) ∈ S
  have he : (T : Set (Row p)) = {r | (fun i ↦ a i (r i)) ∈ S} := by ext; simp [T]
  have ht : Feasible p T := by
    apply projection a (z := z)
    exact fun r hr ↦ hsub (Finset.mem_filter.mp hr).2
  rw [placed_pi hp a hs, ← he, row_mass hp] at ha
  rw [bound, if_neg (not_exists.mpr fun i ↦ (hp i).ne')]
  exact ha.trans (le_iSup_of_le T (le_iSup_of_le ht le_rfl))

lemma upper_product [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Fin n → Measure E)
    [∀ i, IsProbabilityMeasure (q i)] (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hcap : ∀ i x, q i {x} ≤ ENNReal.ofReal (p i))
    {S : Set (Fin n → E)} {z : E} (hs : MeasurableSet S) (hsub : S ⊆ {v | ∑ j, v j = z}) :
    Measure.pi q S ≤ bound p := by
  by_cases h : ∃ i, p i = 0
  · obtain ⟨i, hi⟩ := h
    have hz (x : E) : q i {x} = 0 := by
      simpa [hi] using hcap i x
    rw [no_atom q i hz hs hsub]
    exact bot_le
  have hpos (i) := lt_of_le_of_ne (hp i).1 (Ne.symm (not_exists.mp h i))
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hone (i) : 1 ≤ ENNReal.ofReal (p i) := by
      have hset : ({0} : Set E) = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0
      simpa only [hset, measure_univ] using hcap i 0
    have hd : Measure.pi (fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) {(fun _ ↦ 0)} ≤ bound p := by
      apply positive_bound _ hpos (fun i x ↦ prob_le_one.trans (hone i))
        (measurableSet_singleton _) (z := 0)
      rintro v (rfl : v = fun _ ↦ 0)
      simp
    exact prob_le_one.trans (by simpa using hd)
  · have := Module.Free.infinite ℝ E
    exact positive_bound q hpos hcap hs hsub

lemma upper (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : Universal p (bound p) := by
  intro Ω F mΩ nF rF mF bF μ hμ X hx hind hmode z hz
  have hmap := hind.map_fun_eq_pi_map hx
  have hprob : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i ↦ Measure.isProbabilityMeasure_map (hx i)
  have hcap (i) (x : F) : μ.map (X i) {x} ≤ ENNReal.ofReal (p i) := by
    rw [Measure.map_apply_of_aemeasurable (hx i) (measurableSet_singleton _), ← hmode i]
    exact le_iSup (fun y ↦ μ {ω | X i ω = y}) x
  have hm := aemeasurable_pi_lambda _ hx
  change μ ((fun ω i ↦ X i ω) ⁻¹' {v : Fin n → F | ∑ i, v i = z}) ≤ _
  rw [← Measure.map_apply₀ hm hz, hmap]
  rw [hmap] at hz
  obtain ⟨S, hsub, hs, he⟩ := hz.exists_measurable_subset_ae_eq
  rw [← measure_congr he]
  exact upper_product _ hp hcap hs hsub

/- 每一个可行的行集都能在实数轴上实现，边缘最大原子概率恰为 pᵢ。 -/
lemma lower (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {B : ℝ≥0∞} (hB : Universal p B) :
    bound p ≤ B := by
  classical
  rw [bound]
  split
  · exact bot_le
  next h =>
    have hpos (i) := lt_of_le_of_ne (hp i).1 (Ne.symm (not_exists.mp h i))
    refine iSup_le fun T ↦ iSup_le fun hT ↦ ?_
    obtain ⟨a, z, hsum⟩ := hT
    let q (i : Fin n) := placed (p i) (a i)
    have hq : ∀ i, IsProbabilityMeasure (q i) := fun i ↦ placed_prob (hpos i) _
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i v ↦ v i
    have hx (i) : AEMeasurable (X i) (Measure.pi q) := (measurable_pi_apply i).aemeasurable
    have hind : iIndepFun X (Measure.pi q) :=
      iIndepFun_pi (μ := q) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hm (i) : (⨆ x, Measure.pi q {v | X i v = x}) = ENNReal.ofReal (p i) := by
      rw [← placed_mode (hpos i) (hp i).2 (a i)]
      apply iSup_congr
      intro x
      exact (measurePreserving_eval q i).measure_preimage (measurableSet_singleton x).nullMeasurableSet
    let S := {v : Fin n → ℝ | ∑ i, v i = z}
    have hs : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
    have hbound : Measure.pi (fun i ↦ placed (p i) (a i)) S ≤ B :=
      hB (Fin n → ℝ) ℝ (Measure.pi q) X hx hind hm z hs.nullMeasurableSet
    rw [placed_pi hpos a hs] at hbound
    rw [← row_mass hpos T]
    exact (measure_mono (show (T : Set (Row p)) ⊆ {r | (fun i ↦ a i (r i)) ∈ S} from
      fun r hr ↦ hsum r hr)).trans hbound

/- 在最大原子概率为一半时，余量标签权为零。其余两个标签按实数值排列，
   选择较大标签的坐标集刻画每一行。等和的行因此给出一族反链。 -/
section Half

abbrev Bit := Label (1 / 2)
abbrev Bits (n : ℕ) := Fin n → Bit

lemma bit_count : countFull (1 / 2) = 2 := by
  norm_num [countFull]

lemma bit_pair : ∃ u v : Bit, u ≠ v ∧ ∀ j : Bit, j ≠ 0 ↔ j = u ∨ j = v := by
  have h : (Finset.univ.erase (0 : Bit)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, bit_count]
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h
  refine ⟨u, v, huv, fun j ↦ ?_⟩
  have hj := Finset.ext_iff.mp he j
  simpa using hj

def binaryRow (lo hi : Bits n) (s : Finset (Fin n)) : Bits n :=
  fun i ↦ if i ∈ s then hi i else lo i

lemma binary_inj {lo hi : Bits n} (hne : ∀ i, lo i ≠ hi i) :
    Injective (binaryRow lo hi) := by
  intro s t h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all only [binaryRow, if_true, if_false, iff_self, (hne i), (hne i).symm]

lemma binary_mass (lo hi : Bits n) (hne : ∀ i, lo i ≠ hi i)
    (hnz : ∀ i j, j ≠ 0 ↔ j = lo i ∨ j = hi i) (A : Finset (Finset (Fin n))) :
    (∑ r ∈ A.image (binaryRow lo hi), ∏ i, ENNReal.ofReal (weight (1 / 2) (r i))) =
      (A.card : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ n := by
  rw [Finset.sum_image (binary_inj hne).injOn]
  have hw (s : Finset (Fin n)) (i : Fin n) : weight (1 / 2) (binaryRow lo hi s i) = 1 / 2 := by
    apply if_neg
    apply (hnz i _).mpr
    unfold binaryRow
    split <;> simp
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul]

lemma half_upper (T : Finset (Bits n)) (ht : Feasible (fun _ : Fin n ↦ 1 / 2) T) :
    (∑ r ∈ T, ∏ i, ENNReal.ofReal (weight (1 / 2) (r i))) ≤
      (n.choose (n / 2) : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ n := by
  classical
  obtain ⟨a, z, ha⟩ := ht
  obtain ⟨u, v, huv, hbit⟩ := bit_pair
  have horient (i : Fin n) : ∃ x y : Bit, a i x < a i y ∧
      ∀ j, j ≠ 0 ↔ j = x ∨ j = y := by
    rcases lt_or_gt_of_ne ((a i).injective.ne huv) with h | h
    · exact ⟨u, v, h, hbit⟩
    · exact ⟨v, u, h, fun j ↦ (hbit j).trans or_comm⟩
  choose lo hi hlt hpair using horient
  have hne (i) : lo i ≠ hi i := fun he ↦ (hlt i).ne (congrArg (a i) he)
  let A := Finset.univ.filter fun s ↦ binaryRow lo hi s ∈ T
  have hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    obtain ⟨j, hjt, hjs⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hst⟩)
    have hl : ∑ i, a i (binaryRow lo hi s i) < ∑ i, a i (binaryRow lo hi t i) := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases his : i ∈ s
        · simp [binaryRow, his, hsub his]
        · by_cases hit : i ∈ t
          · simpa [binaryRow, his, hit] using (hlt i).le
          · simp [binaryRow, his, hit]
      · exact ⟨j, Finset.mem_univ _, by simpa [binaryRow, hjt, hjs] using hlt j⟩
    rw [ha _ (Finset.mem_filter.mp hs).2, ha _ (Finset.mem_filter.mp ht).2] at hl
    exact lt_irrefl _ hl
  have hsub : A.image (binaryRow lo hi) ⊆ T := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hs).2
  have hex (r : Bits n) (hr : r ∈ T) (h : r ∉ A.image (binaryRow lo hi)) : ∃ i, r i = 0 := by
    by_contra! hgood
    let s := Finset.univ.filter fun i ↦ r i = hi i
    have he : binaryRow lo hi s = r := by
      funext i
      rcases (hpair i (r i)).mp (hgood i) with hu | hv
      · simp [binaryRow, s, hu, hne i]
      · simp [binaryRow, s, hv]
    exact h (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hr⟩, he⟩)
  have hz (r : Bits n) (hr : r ∈ T) (h : r ∉ A.image (binaryRow lo hi)) :
      (∏ i, ENNReal.ofReal (weight (1 / 2) (r i))) = 0 := by
    obtain ⟨i, hi⟩ := hex r hr h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, weight, if_pos rfl]
    norm_num [bit_count]
  rw [← Finset.sum_subset hsub hz, binary_mass lo hi hne hpair]
  have hcard : A.card ≤ n.choose (n / 2) := by simpa using hA.sperner
  exact mul_le_mul_left (Nat.cast_le.mpr hcard) _

lemma half_exact (n : ℕ) :
    bound (fun _ : Fin n ↦ (1 : ℝ) / 2) =
      (n.choose (n / 2) : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ n := by
  classical
  rw [bound, if_neg (by norm_num)]
  refine le_antisymm (iSup_le fun T ↦ iSup_le (half_upper T)) ?_
  obtain ⟨u, v, huv, hbit⟩ := bit_pair
  let A := Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))
  let lo : Bits n := fun _ ↦ u
  let hi : Bits n := fun _ ↦ v
  let T := A.image (binaryRow lo hi)
  let a : Bit ↪ ℝ := ⟨fun j ↦ (j.val : ℝ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩
  have ht : Feasible (fun _ : Fin n ↦ 1 / 2) T := by
    refine ⟨fun _ ↦ a, n * a u + ((n / 2 : ℕ) : ℝ) * (a v - a u), ?_⟩
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    have hc := (Finset.mem_powersetCard.mp hs).2
    have he (i : Fin n) : a (binaryRow lo hi s i) = a u + if i ∈ s then a v - a u else 0 := by
      by_cases hi' : i ∈ s <;> simp [binaryRow, lo, hi, hi']
    simp_rw [he]
    rw [Finset.sum_add_distrib, Fintype.sum_ite_mem]
    simp [hc, mul_sub]
  refine le_iSup_of_le T (le_iSup_of_le ht ?_)
  change _ ≤ ∑ r ∈ A.image (binaryRow lo hi), ∏ i, ENNReal.ofReal (weight (1 / 2) (r i))
  rw [binary_mass lo hi (fun _ ↦ huv) (fun _ ↦ hbit)]
  simp [A, Finset.card_powersetCard]

end Half

end

end SumConcentration

theorem OMA.solution : type_of% @OMA.S_mo_185157_c2.main := by
  intro n
  exact ⟨fun _ hp ↦ ⟨SumConcentration.upper hp, fun _ hB ↦ SumConcentration.lower hp hB⟩,
    SumConcentration.half_exact n⟩
