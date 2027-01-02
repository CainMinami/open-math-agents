import OMAStatements.S_arxiv_2511_16173_c2
import Mathlib

namespace GibbsP1

open MeasureTheory Topology Finset

variable {N : ℕ}

abbrev prs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2

/-- Square of a product over pairs as a product over ordered pairs. -/
lemma sq_pairs (f : Fin N → Fin N → ℝ) (hs : ∀ i j, f i j = f j i) (h1 : ∀ i, f i i = 1) :
    (∏ p ∈ prs N, f p.1 p.2) ^ 2 = ∏ i, ∏ j, f i j := by
  have h2 : ∏ p ∈ prs N, f p.1 p.2 =
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), f p.1 p.2 := by
    refine Finset.prod_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [hs]
  rw [← Fintype.prod_prod_type', sq]
  nth_rewrite 2 [h2]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : Fin N × Fin N => p.1 < p.2) (fun p => f p.1 p.2)]
  congr 1
  refine Finset.prod_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact not_lt.2 hp.le
  · intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    have : p.1 = p.2 := le_antisymm (not_lt.1 hp') (not_lt.1 hp)
    rw [this, h1]

/-- Choice of a centre in every cluster. -/
lemma centre (x : Fin N → ℂ) (m : ℕ) (hm : ∀ i, (univ.filter fun j => x j = x i).card ≤ m)
    (b : Fin N → Fin N → ℝ) (hs : ∀ i j, b i j = b j i) (hb0 : ∀ i j, 0 < b i j)
    (hb : ∀ i j, i ≠ j → x i = x j → 1 ≤ b i j) :
    ∃ c : Fin N → Fin N, (∀ i, c (c i) = c i) ∧
      (∏ p ∈ prs N, if x p.1 = x p.2 then b p.1 p.2 else 1) ^ 2 ≤
        ∏ j, (if c j = j then 1 else b j (c j)) ^ m := by
  classical
  let f : Fin N → Fin N → ℝ := fun i j => if i ≠ j ∧ x i = x j then b i j else 1
  have hf0 : ∀ i j, 0 < f i j := by intro i j; simp only [f]; split_ifs <;> simp [hb0]
  let star : Fin N → ℝ := fun i => ∏ j, f i j
  have hst0 : ∀ i, 0 < star i := fun i => Finset.prod_pos fun j _ => hf0 i j
  have hq : ∀ i : Fin N, ∃ i', x i' = x i ∧ ∀ l, x l = x i → star l ≤ star i' := by
    intro i
    obtain ⟨i', h1, h2⟩ := Finset.exists_max_image (univ.filter fun l => x l = x i) star
      ⟨i, by simp⟩
    exact ⟨i', by simpa using h1, fun l hl => h2 l (by simpa using hl)⟩
  choose q hq1 hq2 using hq
  -- make the choice depend on the value only
  let c : Fin N → Fin N := fun i => q (((⟨i, rfl⟩ : ∃ l, x l = x i)).choose)
  have hch : ∀ i, x ((⟨i, rfl⟩ : ∃ l, x l = x i)).choose = x i := fun i =>
    (⟨i, rfl⟩ : ∃ l, x l = x i).choose_spec
  have hc1 : ∀ i, x (c i) = x i := fun i => (hq1 _).trans (hch i)
  have hc2 : ∀ i, star i ≤ star (c i) := fun i => hq2 _ i (hch i).symm
  have hcc : ∀ i j, x i = x j → c i = c j := by
    intro i j h
    simp only [c]
    congr 1
    congr 1
    funext l
    rw [h]
  refine ⟨c, fun i => hcc _ _ (hc1 i), ?_⟩
  have e1 : ∏ p ∈ prs N, (if x p.1 = x p.2 then b p.1 p.2 else 1) = ∏ p ∈ prs N, f p.1 p.2 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    simp [f, hne]
  have e2 : ∏ i, star (c i) = ∏ j, (if c j = j then 1 else b j (c j)) ^
      (univ.filter fun i => x i = x j).card := by
    simp only [star]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : x i = x j
    · simp only [hij, if_true, f, hcc i j hij, hc1 j, and_true]
      by_cases h : c j = j
      · simp [h]
      · simp [h, hs j (c j)]
    · simp [f, hc1 i, hij]
  rw [e1, sq_pairs f (fun i j => by simp only [f, hs i j, eq_comm, ne_comm]) (fun i => by simp [f])]
  calc ∏ i, star i ≤ ∏ i, star (c i) :=
        Finset.prod_le_prod (fun i _ => (hst0 i).le) fun i _ => hc2 i
    _ = _ := e2
    _ ≤ _ := by
        refine Finset.prod_le_prod (fun j _ => ?_) fun j _ => ?_
        · split_ifs
          · simp
          · exact pow_nonneg (hb0 _ _).le _
        · refine pow_le_pow_right₀ ?_ (hm j)
          split_ifs with h
          · exact le_rfl
          · exact hb _ _ (fun h' => h h'.symm) (hc1 j).symm

/-- The star forest with exponent `-β`. -/
noncomputable def forest (β : ℝ) (c : Fin N → Fin N) (z : Fin N → ℂ) : ℝ :=
  ∏ j, if c j = j then 1 else ‖z j - z (c j)‖ ^ (-β)

lemma forest_nonneg (β : ℝ) (c : Fin N → Fin N) (z : Fin N → ℂ) : 0 ≤ forest β c z :=
  Finset.prod_nonneg fun j _ => by split_ifs <;> positivity

/-- Pointwise bound of the product over pairs by star forests. -/
lemma pointwise (x : Fin N → ℂ) (m : ℕ) (hm : ∀ i, (univ.filter fun j => x j = x i).card ≤ m)
    (a : ℝ) (ha : 0 < a) (z : Fin N → ℂ)
    (h1 : ∀ i j, x i = x j → ‖z i - z j‖ ≤ 1)
    (h2 : ∀ i j, x i ≠ x j → ‖x i - x j‖ / 2 ≤ ‖z i - z j‖) :
    ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a) ≤
      (∏ p ∈ prs N, if x p.1 = x p.2 then 1 else (‖x p.1 - x p.2‖ / 2) ^ (-a)) *
        ∑ c ∈ univ.filter (fun c : Fin N → Fin N => ∀ i, c (c i) = c i), forest (a * m / 2) c z := by
  classical
  have hK : 0 ≤ ∏ p ∈ prs N, (if x p.1 = x p.2 then 1 else (‖x p.1 - x p.2‖ / 2) ^ (-a)) :=
    Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
  have hS : 0 ≤ ∑ c ∈ univ.filter (fun c : Fin N → Fin N => ∀ i, c (c i) = c i),
      forest (a * m / 2) c z := Finset.sum_nonneg fun c _ => forest_nonneg _ _ _
  by_cases hinj : ∃ p ∈ prs N, z p.1 = z p.2
  · obtain ⟨p, hp, hz⟩ := hinj
    rw [Finset.prod_eq_zero hp (by rw [hz, sub_self, norm_zero, Real.zero_rpow (by linarith)])]
    positivity
  push Not at hinj
  have hne : ∀ i j, i ≠ j → z i ≠ z j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hinj (i, j) (by simpa using h)
    · exact (hinj (j, i) (by simpa using h)).symm
  have hpos : ∀ i j, i ≠ j → 0 < ‖z i - z j‖ := fun i j h =>
    norm_pos_iff.2 (sub_ne_zero.2 (hne i j h))
  let b : Fin N → Fin N → ℝ := fun i j => if i = j then 1 else ‖z i - z j‖ ^ (-a)
  obtain ⟨c, hc1, hc2⟩ := centre x m hm b
    (fun i j => by simp only [b, norm_sub_rev (z i) (z j), eq_comm])
    (fun i j => by
      simp only [b]; split_ifs with h
      · exact one_pos
      · exact Real.rpow_pos_of_pos (hpos i j h) _)
    (fun i j hij hx => by
      simp only [b, hij, if_false]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos i j hij) (h1 i j hx) (by linarith))
  have hsq : ∏ j, (if c j = j then 1 else b j (c j)) ^ m = forest (a * m / 2) c z ^ 2 := by
    unfold forest
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · simp
    · have h' : j ≠ c j := fun h'' => h h''.symm
      simp only [b, h', if_false]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast; ring
  rw [hsq] at hc2
  have hnear : ∏ p ∈ prs N, (if x p.1 = x p.2 then b p.1 p.2 else 1) ≤ forest (a * m / 2) c z :=
    le_of_sq_le_sq hc2 (forest_nonneg _ _ _)
  calc ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a)
      ≤ ∏ p ∈ prs N, ((if x p.1 = x p.2 then 1 else (‖x p.1 - x p.2‖ / 2) ^ (-a)) *
          (if x p.1 = x p.2 then b p.1 p.2 else 1)) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
        by_cases hx : x p.1 = x p.2
        · simp [hx, b, hpne]
        · simp only [hx, if_false, mul_one]
          have : 0 < ‖x p.1 - x p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (h2 _ _ hx) (by linarith)
    _ = _ * _ := Finset.prod_mul_distrib
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hnear.trans ?_) hK
        exact Finset.single_le_sum (f := fun c => forest (a * m / 2) c z)
          (fun c _ => forest_nonneg _ _ _) (by simpa using hc1)

/-- The shear subtracting the centres. -/
noncomputable def shear (c : Fin N → Fin N) (hc : ∀ i, c (c i) = c i) :
    (Fin N → ℂ) ≃ₗ[ℝ] (Fin N → ℂ) where
  toFun z j := if c j = j then z j else z j - z (c j)
  map_add' x y := by
    funext j; simp only [Pi.add_apply]; split_ifs
    · rfl
    · ring
  map_smul' r x := by
    funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
    · rfl
    · rw [smul_sub]
  invFun w j := if c j = j then w j else w j + w (c j)
  left_inv z := by
    funext j; by_cases h : c j = j <;> simp [h, hc]
  right_inv z := by
    funext j; by_cases h : c j = j <;> simp [h, hc]

lemma map_shear (c : Fin N → Fin N) (hc : ∀ i, c (c i) = c i) :
    ∃ κ : ENNReal, κ ≠ 0 ∧ κ ≠ ⊤ ∧
      Measure.map (shear c hc) (volume : Measure (Fin N → ℂ)) = κ • volume := by
  have hdet : LinearMap.det ((shear c hc : (Fin N → ℂ) ≃ₗ[ℝ] (Fin N → ℂ)) :
      (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ)) ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
  refine ⟨_, ?_, ENNReal.ofReal_ne_top, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet⟩
  simpa using hdet

/-- The pair product is measurable. -/
lemma meas_pairs (a : ℝ) :
    Measurable fun z : Fin N → ℂ => ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a) := by
  refine Finset.measurable_fun_prod _ fun p _ => ?_
  have h1 : Measurable fun z : Fin N → ℂ => z p.1 := measurable_pi_apply p.1
  have h2 : Measurable fun z : Fin N → ℂ => z p.2 := measurable_pi_apply p.2
  exact ((h1.sub h2).norm).pow_const _

lemma forest_int (β : ℝ) (hβ : β < 2) (c : Fin N → Fin N) (hc : ∀ i, c (c i) = c i) (R : ℝ) :
    IntegrableOn (forest β c) (Metric.ball (0 : Fin N → ℂ) R) := by
  let g : Fin N → ℂ → ℝ := fun j => (Metric.ball (0 : ℂ) (2 * R)).indicator
    fun w => if c j = j then 1 else ‖w‖ ^ (-β)
  have hg : ∀ j, Integrable (g j) volume := by
    intro j
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    by_cases h : c j = j
    · simp only [h, if_true]
      exact integrableOn_const measure_ball_lt_top.ne
    · simp only [h, if_false]
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := β) (by simp) (by simpa using hβ) ?_ ?_
      · refine Filter.Eventually.of_forall fun w => ?_
        rw [one_mul, Real.norm_of_nonneg (by positivity)]
      · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hG : Integrable (fun w : Fin N → ℂ => ∏ j, g j (w j)) volume :=
    Integrable.fintype_prod (f := g) hg
  obtain ⟨κ, hκ0, hκ, hmap⟩ := map_shear c hc
  have hcont : Continuous (shear c hc) :=
    LinearMap.continuous_of_finiteDimensional
      ((shear c hc : (Fin N → ℂ) ≃ₗ[ℝ] (Fin N → ℂ)) : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ))
  have hG2 : Integrable (fun w : Fin N → ℂ => ∏ j, g j (w j))
      (Measure.map (shear c hc) volume) := by
    rw [hmap]; exact hG.smul_measure hκ
  have hG3 : Integrable (fun z : Fin N → ℂ => ∏ j, g j (shear c hc z j)) volume :=
    hG2.comp_measurable hcont.measurable
  refine hG3.integrableOn.congr_fun ?_ Metric.isOpen_ball.measurableSet
  intro z hz
  simp only [forest]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hzj : ∀ j, ‖z j‖ < R := fun j =>
    lt_of_le_of_lt (norm_le_pi_norm z j) (by simpa using hz)
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) (hzj j)
  by_cases h : c j = j
  · have : z j ∈ Metric.ball (0 : ℂ) (2 * R) := by
      simpa using lt_trans (hzj j) (by linarith)
    simp [g, shear, h, hzj j |>.trans (by linarith : R < 2 * R)]
  · have : ‖z j - z (c j)‖ < 2 * R :=
      lt_of_le_of_lt (norm_sub_le _ _) (by linarith [hzj j, hzj (c j)])
    simp [g, shear, h, this]

/-- Integrability below the threshold. -/
lemma integrable_near (x : Fin N → ℂ) (m : ℕ)
    (hm : ∀ i, (univ.filter fun j => x j = x i).card ≤ m) (a : ℝ) (ha : 0 < a) (h : a * m < 4) :
    IntegrableAtFilter (fun z : Fin N → ℂ => ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a)) (𝓝 x) := by
  have e1 : ∀ᶠ z in 𝓝 x, ∀ i j, x i = x j → ‖z i - z j‖ ≤ 1 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hij : x i = x j
    · have hc : Continuous fun z : Fin N → ℂ => ‖z i - z j‖ := by fun_prop
      have := hc.tendsto x
      simp only [hij, sub_self, norm_zero] at this
      filter_upwards [this.eventually (gt_mem_nhds one_pos)] with z hz _ using hz.le
    · exact Filter.Eventually.of_forall fun z h => absurd h hij
  have e2 : ∀ᶠ z in 𝓝 x, ∀ i j, x i ≠ x j → ‖x i - x j‖ / 2 ≤ ‖z i - z j‖ := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hij : x i = x j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    · have hc : Continuous fun z : Fin N → ℂ => ‖z i - z j‖ := by fun_prop
      have hp : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 hij)
      filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds (half_lt_self hp))] with z hz _
        using hz.le
  have e3 : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball (0 : Fin N → ℂ) (‖x‖ + 1) :=
    Metric.isOpen_ball.mem_nhds (by simp)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  have hint : IntegrableOn (fun z => (∏ p ∈ prs N, if x p.1 = x p.2 then 1 else
      (‖x p.1 - x p.2‖ / 2) ^ (-a)) * ∑ c ∈ univ.filter (fun c : Fin N → Fin N => ∀ i, c (c i) = c i),
        forest (a * m / 2) c z) U := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun c hc => ?_
    exact (forest_int _ (by linarith) c (Finset.mem_filter.1 hc).2 (‖x‖ + 1)).mono_set
      fun z hz => (hU z hz).2.2
  refine Integrable.mono' hint (meas_pairs a).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hUo.measurableSet).2 (Filter.Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ => by positivity)]
  exact pointwise x m hm a ha z (hU z hz).1 (hU z hz).2.1

/-- The configurations with two equal points form a null set. -/
lemma diag_null : volume {z : Fin N → ℂ | ∃ i j, i ≠ j ∧ z i = z j} = 0 := by
  have : {z : Fin N → ℂ | ∃ i j, i ≠ j ∧ z i = z j} ⊆
      ⋃ i, ⋃ j, {z : Fin N → ℂ | i ≠ j ∧ z i = z j} := by
    rintro z ⟨i, j, h⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩
  refine measure_mono_null this (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  let L : (Fin N → ℂ) →ₗ[ℝ] ℂ := (LinearMap.proj i : (Fin N → ℂ) →ₗ[ℝ] ℂ) - (LinearMap.proj j : (Fin N → ℂ) →ₗ[ℝ] ℂ)
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : (Pi.single i 1 : Fin N → ℂ) ∈ LinearMap.ker L := by rw [h]; trivial
    simp [L, Pi.single_apply, Ne.symm hij] at this
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume (LinearMap.ker L) hL)
  rintro z ⟨-, hz⟩
  simp [L, hz]

lemma card_pairs (S : Finset (Fin N)) :
    ((prs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card * 2 = S.card * (S.card - 1) := by
  have h1 : ((prs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card =
      ((univ : Finset (Fin N × Fin N)).filter
        fun p => p.2 < p.1 ∧ p.1 ∈ S ∧ p.2 ∈ S).card := by
    refine Finset.card_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ <;>
      intro p hp <;> simp_all
  have h2 : S.offDiag = ((prs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S) ∪
      ((univ : Finset (Fin N × Fin N)).filter fun p => p.2 < p.1 ∧ p.1 ∈ S ∧ p.2 ∈ S) := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, c⟩
      rcases lt_or_gt_of_ne c with h | h
      · exact Or.inl ⟨h, a, b⟩
      · exact Or.inr ⟨h, a, b⟩
    · rintro (⟨h, a, b⟩ | ⟨h, a, b⟩)
      · exact ⟨a, b, h.ne⟩
      · exact ⟨a, b, h.ne'⟩
  have h3 := Finset.offDiag_card S
  rw [h2, Finset.card_union_of_disjoint, ← h1] at h3
  · rw [Nat.mul_sub_one, ← h3]; ring
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    exact lt_asymm hp.1 hp'.1

/-- Divergence above the threshold. -/
lemma not_integrable_near (x : Fin N → ℂ) (j₀ : Fin N) (m : ℕ) (hm2 : 2 ≤ m)
    (hm : (univ.filter fun j => x j = x j₀).card = m) (a : ℝ) (ha : 0 < a) (h : 4 < a * m) :
    ¬ IntegrableAtFilter (fun z : Fin N → ℂ => ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a)) (𝓝 x) := by
  rintro ⟨s, hs, hint⟩
  set P : (Fin N → ℂ) → ℝ := fun z => ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-a) with hP
  have hP0 : ∀ z, 0 ≤ P z := fun z => Finset.prod_nonneg fun p _ => by positivity
  let c : Fin N → Fin N := fun j => if x j = x j₀ then j₀ else j
  have hc : ∀ i, c (c i) = c i := by
    intro i; by_cases hi : x i = x j₀ <;> simp [c, hi]
  let T := shear c hc
  obtain ⟨κ, hκ0, hκ, hmap⟩ := map_shear c hc
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional
    (T : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ))
  have hT' : Continuous T.symm := LinearMap.continuous_of_finiteDimensional
    (T.symm : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ))
  have e2 : ∀ᶠ z in 𝓝 x, ∀ i j, ‖z i - z j‖ ≤ ‖x i - x j‖ + 1 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    have hcc : Continuous fun z : Fin N → ℂ => ‖z i - z j‖ := by fun_prop
    filter_upwards [(hcc.tendsto x).eventually (gt_mem_nhds (lt_add_one _))] with z hz using hz.le
  have e3 : ∀ᶠ w in 𝓝 (T x), T.symm w ∈ s ∧ ∀ i j, ‖T.symm w i - T.symm w j‖ ≤ ‖x i - x j‖ + 1 := by
    have h1 := hT'.tendsto (T x)
    rw [T.symm_apply_apply] at h1
    exact h1.eventually ((Filter.eventually_mem_set.2 hs).and e2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 e3
  let M : Fin N → Fin N → ℝ := fun i j => ‖x i - x j‖ + 1
  have hM : ∀ i j, 0 < M i j := fun i j => by positivity
  let K : ℝ := ∏ p ∈ prs N, if x p.1 = x p.2 then 1 else M p.1 p.2 ^ (-a)
  have hK : 0 < K := Finset.prod_pos fun p _ => by
    split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos (hM _ _) _
  set S : Finset (Fin N) := univ.filter fun j => x j = x j₀ with hS
  let q := ((prs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card
  have hq : q * 2 = m * (m - 1) := by rw [← hm]; exact card_pairs S
  let Box : ℝ → Set (Fin N → ℂ) := fun ε =>
    Set.pi Set.univ fun j => Metric.ball (T x j) (if c j = j then δ else ε)
  have hvol : ∀ ε, 0 < ε → volume.real (T ⁻¹' (Box ε)) =
      κ.toReal * (Real.pi ^ N * δ ^ (2 * (univ.filter fun j => c j = j).card)) *
        ε ^ (2 * (m - 1)) := by
    intro ε hε
    have hmeas : MeasurableSet (Box ε) :=
      MeasurableSet.univ_pi fun j => Metric.isOpen_ball.measurableSet
    have h1 : volume (T ⁻¹' (Box ε)) = κ * volume (Box ε) := by
      rw [← Measure.map_apply hT.measurable hmeas]
      change Measure.map (shear c hc) volume (Box ε) = _
      rw [hmap]; rfl
    have h2 : (volume (Box ε)).toReal = Real.pi ^ N *
        ∏ j, (if c j = j then δ else ε) ^ 2 := by
      simp only [Box]
      rw [volume_pi_pi, ENNReal.toReal_prod]
      simp only [Complex.volume_ball]
      rw [show Real.pi ^ N = ∏ _j : Fin N, Real.pi by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have : 0 ≤ (if c j = j then δ else ε) := by split_ifs <;> positivity
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal this]
      simp [mul_comm]
    have h3 : ∏ j, (if c j = j then δ else ε) ^ 2 =
        δ ^ (2 * (univ.filter fun j => c j = j).card) * ε ^ (2 * (m - 1)) := by
      have : ∀ j, (if c j = j then δ else ε) ^ 2 = if c j = j then δ ^ 2 else ε ^ 2 := by
        intro j; split_ifs <;> rfl
      simp only [this]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_mul, ← pow_mul]
      have h4 : (univ.filter fun j => ¬ c j = j) = S.erase j₀ := by
        ext j
        by_cases hj : x j = x j₀
        · simp [c, hj, hS, eq_comm]
        · simp [c, hj, hS]
      rw [h4, Finset.card_erase_of_mem (by simp [hS]), hm]
    rw [Measure.real, h1, ENNReal.toReal_mul, h2, h3]
    ring
  -- the lower bound on the box
  have hlow : ∀ ε, 0 < ε → ε < δ → ∀ z ∈ T ⁻¹' (Box ε), z ∈ s ∧
      ((∀ i j, i ≠ j → z i ≠ z j) → 2 * ε ≤ 1 → K * ((2 * ε) ^ (-a)) ^ q ≤ P z) := by
    intro ε hε hεδ z hz
    have hz' : ∀ j, ‖T z j - T x j‖ < if c j = j then δ else ε := by
      intro j
      have := hz j (Set.mem_univ j)
      simpa [dist_eq_norm] using this
    have hzb : T z ∈ Metric.ball (T x) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      rw [dist_eq_norm]
      refine (hz' j).trans_le ?_
      split_ifs <;> linarith
    have h1 := hball _ hzb
    rw [T.symm_apply_apply] at h1
    refine ⟨h1.1, fun hne h2ε => ?_⟩
    have hcl : ∀ i, i ∈ S → ‖z i - z j₀‖ < ε := by
      intro i hi
      have hi' : x i = x j₀ := by simpa [hS] using hi
      by_cases hij : i = j₀
      · simp [hij, hε]
      · have h2 := hz' i
        have h3 : c i = j₀ := by simp [c, hi']
        have h4 : c i ≠ i := by rw [h3]; exact fun h => hij h.symm
        have h5 : j₀ ≠ i := fun h => hij h.symm
        simpa [T, shear, h3, h4, h5, hi'] using h2
    have e : K * ((2 * ε) ^ (-a)) ^ q = ∏ p ∈ prs N,
        ((if x p.1 = x p.2 then 1 else M p.1 p.2 ^ (-a)) *
          (if p.1 ∈ S ∧ p.2 ∈ S then (2 * ε) ^ (-a) else 1)) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
    rw [e]
    refine Finset.prod_le_prod (fun p _ => ?_) fun p hp => ?_
    · have := (hM p.1 p.2)
      split_ifs <;> positivity
    · have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
      have hpos : 0 < ‖z p.1 - z p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne _ _ hpne))
      by_cases hpS : p.1 ∈ S ∧ p.2 ∈ S
      · have hx1 : x p.1 = x j₀ := by simpa [hS] using hpS.1
        have hx2 : x p.2 = x j₀ := by simpa [hS] using hpS.2
        simp only [hpS, and_self, if_true, hx1, hx2, one_mul]
        refine Real.rpow_le_rpow_of_nonpos hpos ?_ (by linarith)
        have h6 := hcl _ hpS.1
        have h7 := hcl _ hpS.2
        have h8 : z p.1 - z p.2 = (z p.1 - z j₀) - (z p.2 - z j₀) := by ring
        rw [h8]
        exact (norm_sub_le _ _).trans (by linarith)
      · simp only [hpS, if_false, mul_one]
        by_cases hx : x p.1 = x p.2
        · simp only [hx, if_true]
          refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos ?_ (by linarith)
          have := h1.2 p.1 p.2
          simpa [hx] using this
        · simp only [hx, if_false]
          exact Real.rpow_le_rpow_of_nonpos hpos (h1.2 _ _) (by linarith)
  -- Markov
  obtain ⟨A, hA, hbound⟩ : ∃ A : ℝ, 0 < A ∧ ∀ ε, 0 < ε → ε < δ → 2 * ε ≤ 1 →
      A * (((2 * ε) ^ (-a)) ^ q * ε ^ (2 * (m - 1))) ≤ ∫ z in s, P z := by
    refine ⟨K * (κ.toReal * (Real.pi ^ N * δ ^ (2 * (univ.filter fun j => c j = j).card))), ?_, ?_⟩
    · have := ENNReal.toReal_pos hκ0 hκ
      have := Real.pi_pos
      positivity
    · intro ε hε hεδ h2ε
      have hM1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict s)
        (Filter.Eventually.of_forall hP0) hint (K * ((2 * ε) ^ (-a)) ^ q)
      refine le_trans ?_ hM1
      have h1 : volume.real (T ⁻¹' (Box ε)) ≤
          (volume.restrict s).real {z | K * ((2 * ε) ^ (-a)) ^ q ≤ P z} := by
        have hfin : (volume.restrict s) {z | K * ((2 * ε) ^ (-a)) ^ q ≤ P z} ≠ ⊤ := by
          refine (hint.measure_ge_lt_top ?_).ne
          positivity
        refine ENNReal.toReal_mono hfin ?_
        rw [← measure_sdiff_null (s := T ⁻¹' (Box ε)) diag_null]
        refine le_trans ?_ (Measure.le_restrict_apply _ _)
        refine measure_mono fun z hz => ?_
        have h2 := hlow ε hε hεδ z hz.1
        refine ⟨h2.2 (fun i j hij hzz => hz.2 ⟨i, j, hij, hzz⟩) h2ε, h2.1⟩
      rw [hvol ε hε] at h1
      have h3 : 0 ≤ K * ((2 * ε) ^ (-a)) ^ q := by positivity
      calc _ = K * ((2 * ε) ^ (-a)) ^ q * (κ.toReal * (Real.pi ^ N *
            δ ^ (2 * (univ.filter fun j => c j = j).card)) * ε ^ (2 * (m - 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h3
  -- blow up
  let γ : ℝ := a * q - 2 * ((m : ℝ) - 1)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm2
  have hγ : 0 < γ := by
    have hq' : (q : ℝ) * 2 = m * ((m : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hq
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
      exact this
    have : γ * 2 = (a * m - 4) * ((m : ℝ) - 1) := by
      simp only [γ]; linear_combination a * hq'
    have h2 : 0 < (a * m - 4) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hform : ∀ ε : ℝ, 0 < ε → ((2 * ε) ^ (-a)) ^ q * ε ^ (2 * (m - 1)) =
      (2 ^ (-a)) ^ q * ε ^ (-γ) := by
    intro ε hε
    rw [Real.mul_rpow (by norm_num) hε.le, mul_pow, mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    simp only [γ]; ring
  have hlim : Filter.Tendsto (fun ε : ℝ => A * ((2 ^ (-a)) ^ q * ε ^ (-γ))) (𝓝[>] 0) Filter.atTop := by
    have h1 := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hγ)
    have h2 : (0 : ℝ) < (2 ^ (-a)) ^ q := by positivity
    exact (h1.const_mul_atTop h2).const_mul_atTop hA
  have hev := hlim.eventually (Filter.eventually_gt_atTop (∫ z in s, P z))
  have hsm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min δ (1 / 2) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hev.and hsm).and self_mem_nhdsWithin).exists
  have h3' : 0 < ε := h3
  have h4 := hbound ε h3' (h2.trans_le (min_le_left _ _))
    (by linarith [h2.trans_le (min_le_right δ (1 / 2))])
  rw [hform ε h3'] at h4
  linarith

open OMA.S_arxiv_2511_16173_c2

lemma density_eq (N : ℕ) (c : ℝ) : density N c = fun z : Fin N → ℂ =>
    ∏ p ∈ prs N, ‖z p.1 - z p.2‖ ^ (-(2 * c * (2 / ((N : ℝ) - 1)))) := by
  funext z
  unfold density
  rw [norm_prod, Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _]

lemma mult_eq (x : Fin N → ℂ) (i : Fin N) : mult x i = (univ.filter fun j => x j = x i).card := by
  classical
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma lub {S : Set ℝ} {v : ℝ} (hv : 0 < v) (h1 : ∀ c ∈ S, c ≤ v) (h2 : ∀ c, 0 < c → c < v → c ∈ S) :
    IsLUB S v := by
  refine ⟨h1, fun b hb => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 : max b 0 < v := max_lt hcon hv
  have h4 := hb (h2 ((max b 0 + v) / 2) (by linarith [le_max_right b 0]) (by linarith))
  linarith [le_max_left b 0]

lemma good (hN : 2 ≤ N) (x : Fin N → ℂ) (m : ℕ) (hm1 : 1 ≤ m) (hm : ∀ i, mult x i ≤ m) (c : ℝ)
    (hc : 0 < c) (h : c < ((N : ℝ) - 1) / m) : IntegrableAtFilter (density N c) (𝓝 x) volume := by
  have hN' : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [density_eq]
  refine integrable_near x m (fun i => by rw [← mult_eq]; exact hm i) _ (by positivity) ?_
  rw [lt_div_iff₀ hm'] at h
  rw [show 2 * c * (2 / ((N : ℝ) - 1)) * m = 4 * (c * m) / ((N : ℝ) - 1) by ring, div_lt_iff₀ hN']
  linarith

lemma bad (hN : 2 ≤ N) (x : Fin N → ℂ) (m : ℕ) (hm2 : 2 ≤ m) (i : Fin N) (hm : mult x i = m) (c : ℝ)
    (h : IntegrableAtFilter (density N c) (𝓝 x) volume) : c ≤ ((N : ℝ) - 1) / m := by
  by_contra hcon
  push Not at hcon
  have hN' : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc : 0 < c := lt_trans (by positivity) hcon
  rw [density_eq] at h
  refine not_integrable_near x i m hm2 (by rw [← mult_eq]; exact hm) _ (by positivity) ?_ h
  rw [div_lt_iff₀ hm'] at hcon
  rw [show 2 * c * (2 / ((N : ℝ) - 1)) * m = 4 * (c * m) / ((N : ℝ) - 1) by ring, lt_div_iff₀ hN']
  linarith

end GibbsP1

open OMA.S_arxiv_2511_16173_c2 GibbsP1 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16173_c2.main := by
  intro N hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro x m hm2 hm ⟨i, hi⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    refine lub (by positivity) (fun c hc => bad hN x m hm2 i hi c (hc.2 x rfl)) ?_
    intro c h0 h1
    refine ⟨h0.le, fun y hy => ?_⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact good hN x m (by omega) hm c h0 h1
  · have e : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / N := by field_simp
    have hle : ∀ (x : Fin N → ℂ) i, mult x i ≤ N := by
      intro x i
      rw [mult_eq]
      exact (Finset.card_le_univ _).trans (by simp)
    rw [e]
    refine lub (by positivity) (fun c hc => bad hN 0 N hN ⟨0, by omega⟩ ?_ c (hc.2 0 trivial)) ?_
    · rw [mult_eq]; simp
    · intro c h0 h1
      exact ⟨h0.le, fun y _ => good hN y N (by omega) (hle y) c h0 h1⟩
  · intro h4
    have hm2 : 2 ≤ N / 2 := by omega
    have hmpos : (0 : ℝ) < (N / 2 : ℕ) := by exact_mod_cast (by omega : 0 < N / 2)
    have h2m : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    have h4r : (4 : ℝ) ≤ N := by exact_mod_cast h4
    refine ⟨?_, ?_, ?_⟩
    · let x : Fin N → ℂ := fun i => if (i : ℕ) < N / 2 then 0 else ((i : ℕ) : ℂ)
      have hx0 : ∀ i : Fin N, (i : ℕ) < N / 2 → mult x i = N / 2 := by
        intro i hi
        rw [mult_eq]
        have : (Finset.univ.filter fun j => x j = x i) =
            Finset.univ.filter fun j : Fin N => (j : ℕ) < N / 2 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, hi, if_true]
          by_cases hj : (j : ℕ) < N / 2
          · simp [hj]
          · have : (j : ℕ) ≠ 0 := by omega
            simp only [hj, if_false, iff_false]
            exact_mod_cast this
        rw [this, Fin.card_filter_val_lt]
        omega
      have hx1 : ∀ i : Fin N, ¬ (i : ℕ) < N / 2 → mult x i = 1 := by
        intro i hi
        rw [mult_eq, Finset.card_eq_one]
        refine ⟨i, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, hi, if_false,
          Finset.mem_singleton]
        by_cases hj : (j : ℕ) < N / 2
        · have h5 : (i : ℕ) ≠ 0 := by omega
          have h6 : j ≠ i := by rintro rfl; exact hi hj
          simp only [hj, if_true, h6, iff_false]
          exact fun h => h5 (by exact_mod_cast h.symm)
        · simp only [hj, if_false, Nat.cast_inj]
          exact Fin.val_inj
      have hxs : x ∈ semistable N := by
        intro i
        by_cases hi : (i : ℕ) < N / 2
        · rw [hx0 i hi]; omega
        · rw [hx1 i hi]; omega
      refine lub (by positivity)
        (fun c hc => bad hN x (N / 2) hm2 ⟨0, by omega⟩ (hx0 _ (by simp; omega)) c (hc.2 x hxs)) ?_
      intro c h0 h1
      refine ⟨h0.le, fun y hy => good hN y (N / 2) (by omega) (fun i => ?_) c h0 h1⟩
      have := hy i
      omega
    · have : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4r
      linarith
    · have e : 2 * (1 - 1 / (N : ℝ)) = 2 * ((N : ℝ) - 1) / N := by field_simp
      rw [e, div_le_div_iff₀ (by linarith) hmpos]
      nlinarith
