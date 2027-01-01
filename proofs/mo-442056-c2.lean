import OMAStatements.S_mo_442056_c2

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace OMA.S_mo_442056_c2

noncomputable section

private def W {ι : Type} [Fintype ι] (a z : ι → ℝ) : ℝ≥0∞ :=
  ∏ i, (ENNReal.ofReal |z i|) ^ (-a i)

private lemma measW {ι : Type} [Fintype ι] (a : ι → ℝ) : Measurable (W a) := by
  unfold W
  fun_prop

private def box (ι : Type) : Set (ι → ℝ) :=
  univ.pi fun _ => Icc (-1) 1

private lemma box_finite {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, a i < 1) :
    (∫⁻ z in box ι, W a z) < ⊤ := by
  let f (i : ι) (u : ℝ) := |u| ^ (-a i)
  have hf (i : ι) : IntegrableOn (f i) (Icc (-1) 1) := by
    have h : LocallyIntegrable (f i) volume := by
      apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := a i) (by simp)
        (by simpa using ha i)
      · refine ae_of_all _ fun u => ?_
        simp only [f, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
        exact le_rfl
      · unfold f
        exact (by fun_prop : Measurable (fun u : ℝ => |u| ^ (-a i))).aestronglyMeasurable
    exact h.integrableOn_isCompact isCompact_Icc
  let m := (volume : Measure (ι → ℝ)).restrict (box ι)
  have hi : Integrable (fun z : ι → ℝ => ∏ i, f i (z i)) m := by
    unfold m box
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (f := f) hf
  have hp (z : ι → ℝ) (i : ι) : 0 ≤ f i (z i) := Real.rpow_nonneg (abs_nonneg _) _
  have hz : ∀ᵐ z : ι → ℝ ∂m, ∀ i, z i ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_all_iff, volume_pi]
    exact fun i => Measure.ae_eval_ne _ i 0
  have he : W a =ᵐ[m] (fun z => ENNReal.ofReal (∏ i, f i (z i))) := by
    filter_upwards [hz] with z h
    rw [W, ENNReal.ofReal_prod_of_nonneg (fun i _ => hp z i)]
    exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (h i))
  rw [lintegral_congr_ae he]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    hi.aestronglyMeasurable (ae_of_all _ fun z => Finset.prod_nonneg (fun i _ => hp z i))).2 hi)

variable {N : ℕ}

private abbrev S (N : ℕ) := Metric.sphere (0 : E N) 1
private abbrev H (N : ℕ) : Measure (E N) := μH[((N - 1 : ℕ) : ℝ)]
private abbrev J (k : Fin N) := {i : Fin N // i ≠ k}

private lemma cardJ (k : Fin N) : Fintype.card (J k) = N - 1 := by
  simp [J, Ne, Fintype.card_subtype_compl]

private def πk (z : E N) (k : Fin N) (y : E N) : J k → ℝ :=
  fun i => y i.val - z i.val

private lemma contπ (z : E N) (k : Fin N) : Continuous (πk z k) := by
  unfold πk
  fun_prop

private lemma sphere_sq {y : E N} (hy : y ∈ S N) (k : Fin N) :
    1 - ∑ i : J k, (y i.val)^2 = (y k)^2 := by
  have hn : ‖y‖ = 1 := by simpa [S, Metric.mem_sphere] using hy
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [hn, one_pow, Fintype.sum_eq_add_sum_subtype_ne _ k] at h
  exact sub_eq_of_eq_add h

private def graph (z : E N) (k : Fin N) (u : J k → ℝ) : E N :=
  WithLp.toLp 2 fun i =>
    if h : i ≠ k then u ⟨i,h⟩ + z i
    else (if 0 < z k then (1 : ℝ) else -1) *
      Real.sqrt (1 - ∑ j : J k, (u j + z j.val)^2)

private lemma chart {z : E N} (hz : z ∈ S N) (k : Fin N) (hk : z k ≠ 0) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 (πk z k z), LipschitzOnWith K (graph z k) V := by
  apply ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
  rw [contDiffAt_piLp]
  intro i
  simp only [graph, WithLp.ofLp_toLp]
  split
  · fun_prop
  · refine ContDiffAt.mul contDiffAt_const ?_
    apply ContDiffAt.sqrt
    · fun_prop
    · simpa [πk, sphere_sq hz k] using (pow_ne_zero 2 hk)

private lemma chart_inv {z : E N} (k : Fin N) (hk : z k ≠ 0) :
    ∀ᶠ y in 𝓝[S N] z, graph z k (πk z k y) = y := by
  have hc : Continuous (fun y : E N => y k) := by fun_prop
  have hs : ∀ᶠ y in 𝓝 z, (if 0 < z k then (1 : ℝ) else -1) * |y k| = y k := by
    rcases hk.lt_or_gt with h | h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp [if_neg (not_lt.mpr h.le), abs_of_neg (show y k < 0 from hy)]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [h, abs_of_pos (show 0 < y k from hy)]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with y h hy
  ext i
  by_cases hi : i ≠ k
  · simp [graph, hi, πk]
  · have hi' := not_ne_iff.mp hi
    subst i
    simpa [graph, πk, sphere_sq hy k, Real.sqrt_sq_eq_abs] using h

private def LF (z : E N) (f : E N → ℝ≥0∞) : Prop :=
  ∃ U ∈ 𝓝[S N] z, (∫⁻ y in U, f y ∂H N) < ⊤

private lemma LF.mono {z : E N} {f g : E N → ℝ≥0∞} (hg : LF z g)
    (hm : Measurable g) (h : ∀ᶠ y in 𝓝[S N] z, f y ≤ g y) : LF z f := by
  obtain ⟨U, hU, hu⟩ := hg
  refine ⟨U ∩ {y | f y ≤ g y}, inter_mem hU h, ?_⟩
  exact (setLIntegral_mono hm (fun _ hy => hy.2)).trans_lt
    ((lintegral_mono_set inter_subset_left).trans_lt hu)

private lemma LF.add {z : E N} {f g : E N → ℝ≥0∞} (hf : LF z f) (hg : LF z g)
    (hm : Measurable f) : LF z (fun y => f y + g y) := by
  obtain ⟨U, hU, hu⟩ := hf
  obtain ⟨V, hV, hv⟩ := hg
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  rw [lintegral_add_left hm]
  exact ENNReal.add_lt_top.mpr ⟨(lintegral_mono_set inter_subset_left).trans_lt hu,
    (lintegral_mono_set inter_subset_right).trans_lt hv⟩

private lemma LF.mul {z : E N} {f : E N → ℝ≥0∞} (hf : LF z f) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : LF z (fun y => c * f y) := by
  obtain ⟨U, hU, hu⟩ := hf
  refine ⟨U, hU, ?_⟩
  rw [lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_lt_top hc.lt_top hu

private lemma small (z : E N) : ∀ᶠ y in 𝓝[S N] z, ∀ i : Fin N, |y i - z i| ≤ 1 := by
  rw [eventually_all]
  intro i
  have hc : Continuous (fun y : E N => |y i - z i|) := by fun_prop
  exact hc.continuousWithinAt (Iic_mem_nhds (by simp : |z i - z i| < 1))

/- 在 z 的第 k 个坐标非零时，局部逆图是 Lipschitz 的。
   于是投影后的面积测度受常数倍的立方体 Lebesgue 测度控制。 -/
private lemma projected {z : E N} (hz : z ∈ S N) (k : Fin N) (hk : z k ≠ 0)
    (a : J k → ℝ) (ha : ∀ i, a i < 1) :
    LF z (fun y => W a (πk z k y)) := by
  obtain ⟨K, V, hV, hL⟩ := chart hz k hk
  let d : ℝ := ((N - 1 : ℕ) : ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  let U := {y | πk z k y ∈ V ∧ πk z k y ∈ box (J k) ∧ graph z k (πk z k y) = y}
  have hU : U ∈ 𝓝[S N] z := by
    have hv : ∀ᶠ y in 𝓝[S N] z, πk z k y ∈ V := (contπ z k).continuousWithinAt hV
    filter_upwards [hv, small z, chart_inv k hk] with y hy hsy hi
    exact ⟨hy, mem_univ_pi.mpr (fun i => abs_le.mp (hsy i.val)), hi⟩
  have hvol : (μH[d] : Measure (J k → ℝ)) = volume := by
    simpa only [cardJ, d] using (hausdorffMeasure_pi_real (ι := J k))
  have hmap : ((H N).restrict U).map (πk z k) ≤
      (K : ℝ≥0∞) ^ d • (volume : Measure (J k → ℝ)).restrict (box (J k)) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply (contπ z k).measurable hA,
        Measure.restrict_apply ((contπ z k).measurable hA),
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, ← hvol]
    have hi : πk z k ⁻¹' A ∩ U ⊆ graph z k '' ((A ∩ box (J k)) ∩ V) := by
      intro y hy
      exact ⟨πk z k y, ⟨⟨hy.1, hy.2.2.1⟩, hy.2.1⟩, hy.2.2.2⟩
    exact (measure_mono hi).trans (((hL.mono inter_subset_right).hausdorffMeasure_image_le hd).trans
      (mul_le_mul_right (measure_mono inter_subset_left) _))
  refine ⟨U, hU, ?_⟩
  rw [← lintegral_map (measW a) (contπ z k).measurable]
  apply (lintegral_mono' hmap le_rfl).trans_lt
  rw [lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top).lt_top
    (box_finite a ha)

private lemma anti {a u v : ℝ} (ha : 0 ≤ a) (h : u ≤ v) :
    (ENNReal.ofReal v) ^ (-a) ≤ (ENNReal.ofReal u) ^ (-a) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) ha)

private lemma splitPower (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal x) ^ (-(a + b)) =
      (ENNReal.ofReal x) ^ (-a) * (ENNReal.ofReal x) ^ (-b) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_add_of_nonneg a b ha hb,
      ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb ENNReal.ofReal_ne_top))
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg ha ENNReal.ofReal_ne_top)),
      ENNReal.rpow_neg, ENNReal.rpow_neg]

/- 若其余坐标偏差的乘积至多为第 k 个偏差的两倍，就能把第 k 个因子的
   指数分配到每一个剩余坐标上。每个新指数正好是题设中的两项之和。 -/
private def major (a : Fin N → ℝ) (z : E N) (k : Fin N) (y : E N) :=
  (ENNReal.ofReal (1/2)) ^ (-a k) *
    W (fun i : J k => a k + a i.val) (πk z k y)

private lemma major_meas (a : Fin N → ℝ) (z : E N) (k : Fin N) :
    Measurable (major a z k) :=
  measurable_const.mul ((measW _).comp (contπ z k).measurable)

private lemma major_finite {a : Fin N → ℝ} (ha : ∀ i j, i ≠ j → a i + a j < 1)
    {z : E N} (hz : z ∈ S N) (k : Fin N) (hk : z k ≠ 0) : LF z (major a z k) := by
  exact (projected hz k hk (fun i => a k + a i.val) (fun i => ha _ _ i.property.symm)).mul
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) ENNReal.ofReal_ne_top)

private lemma bound {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (z y : E N) (k : Fin N)
    (h : (∏ i : J k, |y i.val - z i.val|) ≤ 2 * |y k - z k|) :
    W a (fun i => y i - z i) ≤ major a z k y := by
  have hx := anti (ha k) (show 1/2 * (∏ i : J k, |y i.val - z i.val|) ≤ |y k - z k| by
    linarith)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.prod_rpow_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)] at hx
  rw [W, Fintype.prod_eq_mul_prod_subtype_ne _ k]
  refine (mul_le_mul_left hx _).trans_eq ?_
  unfold major W πk
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (splitPower _ (ha k) (ha i.val)).symm

private lemma twoCoords {z y : E N} (hs : ∀ i : Fin N, |y i - z i| ≤ 1)
    {k l : Fin N} (hl : l ≠ k) (h : |y l - z l| ≤ |y k - z k|) :
    (∏ i : J k, |y i.val - z i.val|) ≤ 2 * |y k - z k| := by
  refine (Finset.prod_le_prod_of_subset_of_le_one
    (Finset.subset_univ {show J k from ⟨l,hl⟩}) (fun i _ => abs_nonneg _)
    (fun i _ _ => hs i.val)).trans ?_
  rw [Finset.prod_singleton]
  change |y l - z l| ≤ _
  linarith [abs_nonneg (y k - z k)]

/- 在坐标轴端点，两个横向坐标的绝对值之积至多是轴向偏差的两倍。 -/
private lemma axis (hN : 3 ≤ N) {z y : E N} (hz : z ∈ S N) (hy : y ∈ S N)
    (hs : ∀ i : Fin N, |y i - z i| ≤ 1) (k : Fin N) (hk : ∀ i : J k, z i.val = 0) :
    (∏ i : J k, |y i.val - z i.val|) ≤ 2 * |y k - z k| := by
  have : Nontrivial (J k) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [cardJ]; omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne (J k)
  refine (Finset.prod_le_prod_of_subset_of_le_one
    (Finset.subset_univ {i,j}) (fun _ _ => abs_nonneg _) (fun u _ _ => hs u.val)).trans ?_
  rw [Finset.prod_pair hij, hk i, hk j, sub_zero, sub_zero]
  have hsq := sphere_sq hy k
  have hzsq : 1 = (z k)^2 := by simpa [hk] using sphere_sq hz k
  have hyz (m : J k) : (y m.val)^2 ≤ 1 - (y k)^2 := by
    have hm : (y m.val)^2 ≤ ∑ i : J k, (y i.val)^2 :=
      Finset.single_le_sum (f := fun i : J k => (y i.val)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ m)
    linarith
  have hprod : |y i.val| * |y j.val| ≤ 1 - (y k)^2 := by
    nlinarith [hyz i, hyz j, sq_abs (y i.val), sq_abs (y j.val),
      sq_nonneg (|y i.val| - |y j.val|)]
  have hm : |z k + y k| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hyz i, sq_nonneg (y i.val), sq_nonneg (z k - y k)]
  calc
    _ ≤ 1 - (y k)^2 := hprod
    _ = (z k + y k) * (z k - y k) := by nlinarith
    _ ≤ |(z k + y k) * (z k - y k)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, abs_sub_comm (z k) (y k)]
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

/- 若中心有两个非零坐标，在这两者中选偏差较大的一个作为删去的坐标。
   两个投影的可积上界之和覆盖整个邻域，故无需在区域边界处另作换元。 -/
private lemma centered (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) {z : E N} (hz : z ∈ S N) :
    LF z (fun y => W a (fun i => y i - z i)) := by
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h
    have h0 : z = 0 := by ext i; exact h i
    simp [h0, S] at hz
  have hf := major_finite hp hz k hk
  by_cases h : ∀ i : J k, z i.val = 0
  · refine hf.mono (major_meas a z k) ?_
    filter_upwards [small z, self_mem_nhdsWithin] with y hs hy
    exact bound ha z y k (axis hN hz hy hs k h)
  · push Not at h
    obtain ⟨l,hl⟩ := h
    have hg := major_finite hp hz l.val hl
    refine (hf.add hg (major_meas a z k)).mono
      ((major_meas a z k).add (major_meas a z l.val)) ?_
    filter_upwards [small z] with y hs
    rcases le_total |y l.val - z l.val| |y k - z k| with he | he
    · exact (bound ha z y k (twoCoords hs l.property he)).trans le_self_add
    · exact (bound ha z y l.val (twoCoords hs l.property.symm he)).trans le_add_self

/- 每个固定平移，在中心足够小的邻域里都可用中心本身代替。 -/
private lemma shifted (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) (x : Fin N → ℝ) {z : E N} (hz : z ∈ S N) :
    LF z (fun y => W a (fun i => y i - x i)) := by
  have hm : Measurable (fun y : E N => W a (fun i => y i - z i)) :=
    (measW a).comp (show Measurable (fun y : E N => fun i => y i - z i) by fun_prop)
  refine (centered hN ha hp hz).mono hm ?_
  have hh : ∀ᶠ y in 𝓝[S N] z, ∀ i : Fin N, |y i - z i| ≤ |y i - x i| := by
    rw [eventually_all]
    intro i
    by_cases he : z i = x i
    · exact Eventually.of_forall fun y => le_of_eq (by rw [he])
    have hf : Continuous (fun y : E N => |y i - z i|) := by fun_prop
    have hg : Continuous (fun y : E N => |y i - x i|) := by fun_prop
    have hlt : |z i - z i| < |z i - x i| := by simp [sub_ne_zero.mpr he]
    exact (hf.continuousWithinAt.eventually_lt hg.continuousWithinAt hlt).mono
      fun _ h => h.le
  filter_upwards [hh] with y hy
  exact Finset.prod_le_prod' (fun i _ => anti (ha i) (hy i))

private lemma onSphere (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) (x : Fin N → ℝ) :
    (∫⁻ y, W a (fun i => y i - x i) ∂surface N) < ⊤ := by
  let f (y : E N) := W a (fun i => y i - x i)
  refine (isCompact_sphere (0 : E N) 1).induction_on
    (p := fun U => (∫⁻ y in U, f y ∂H N) < ⊤) (by simp)
    (fun _ _ hst ht => (lintegral_mono_set hst).trans_lt ht)
    (fun s t hs ht => (lintegral_union_le f s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, ht⟩))
    (fun _ hz => shifted hN ha hp x hz)

private lemma rotated (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) (x : Fin N → ℝ)
    (b : OrthonormalBasis (Fin N) ℝ (E N)) :
    (∫⁻ y, W a (fun i => b.repr y i - x i) ∂surface N) < ⊤ := by
  let f (y : E N) := W a (fun i => y i - x i)
  have hf : Measurable f :=
    (measW a).comp (show Measurable (fun y : E N => fun i => y i - x i) by fun_prop)
  have hm : MeasurePreserving b.repr (H N) (H N) :=
    b.repr.toIsometryEquiv.measurePreserving_hausdorffMeasure _
  have hpre : b.repr ⁻¹' S N = S N := by
    ext y
    simp [S]
  have ht := hm.setLIntegral_comp_preimage (s := S N) Metric.isClosed_sphere.measurableSet hf
  rw [hpre] at ht
  exact ht.trans_lt (onSphere hN ha hp x)

private lemma scaled (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) (x : Fin N → ℝ)
    (b : OrthonormalBasis (Fin N) ℝ (E N)) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    (∫⁻ y, ∏ i, factor (r i • b i) (x i) (a i) y ∂surface N) < ⊤ := by
  let c := ∏ i, (ENNReal.ofReal (r i)) ^ (-a i)
  have hc : c ≠ ⊤ := ENNReal.prod_ne_top fun i _ =>
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (hr i)).ne' ENNReal.ofReal_ne_top
  have he (y : E N) : (∏ i, factor (r i • b i) (x i) (a i) y) =
      c * W a (fun i => b.repr y i - x i / r i) := by
    unfold c W
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : ⟪y, r i • b i⟫ - x i = r i * (b.repr y i - x i / r i) := by
      rw [inner_smul_right, b.repr_apply_apply, real_inner_comm y, mul_sub,
        mul_div_cancel₀ _ (hr i).ne']
    rw [factor, hi, abs_mul, abs_of_pos (hr i), ENNReal.ofReal_mul (hr i).le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_lt_top hc.lt_top (rotated hN ha hp _ b)

private lemma area_pos (hN : 3 ≤ N) : 0 < surface N univ := by
  let k : Fin N := ⟨0, by omega⟩
  let D := {u : J k → ℝ | (∑ i, (u i)^2) < 1}
  have hD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hpos : 0 < volume D := hD.measure_pos volume ⟨0, by simp [D]⟩
  have hcover : D ⊆ πk 0 k '' S N := by
    intro u hu
    have hsum : 0 ≤ 1 - ∑ i, (u i)^2 := sub_nonneg.mpr (le_of_lt hu)
    have hi (i : J k) : graph 0 k u i.val = u i := by
      simp [graph, i.property]
    have hk : (graph 0 k u k)^2 = 1 - ∑ i, (u i)^2 := by
      simp [graph, Real.sq_sqrt hsum]
    refine ⟨graph 0 k u, ?_, ?_⟩
    · have hn : ‖graph 0 k u‖^2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_eq_add_sum_subtype_ne _ k, hk]
        simp_rw [hi]
        ring
      rw [S, Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg (graph 0 k u)]
    · ext i
      simpa [πk] using hi i
  have hL : LipschitzWith 1 (πk 0 k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    simpa [πk, dist_eq_norm] using PiLp.norm_apply_le (x - y) i.val
  have hc := hL.hausdorffMeasure_image_le
    (show 0 ≤ ((N - 1 : ℕ) : ℝ) by positivity) (S N)
  have hv : (μH[((N - 1 : ℕ) : ℝ)] : Measure (J k → ℝ)) = volume := by
    simpa only [cardJ] using (hausdorffMeasure_pi_real (ι := J k))
  rw [hv, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hc
  rw [surface, Measure.restrict_apply_univ]
  exact hpos.trans_le ((measure_mono hcover).trans hc)

private lemma probability (hN : 3 ≤ N) : sphereProbability N univ = 1 := by
  have hf : surface N univ < ⊤ := by
    simpa [W] using onSphere hN (a := fun _ => 0) (by simp) (by simp) 0
  rw [sphereProbability, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (area_pos hN).ne' hf.ne]

private lemma finite_product (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, i ≠ j → a i + a j < 1) (x : Fin N → ℝ)
    (b : OrthonormalBasis (Fin N) ℝ (E N)) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    (∫⁻ y, ∏ i, factor (r i • b i) (x i) (a i) y ∂sphereProbability N) < ⊤ := by
  rw [sphereProbability, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (area_pos hN))
    (scaled hN ha hp x b hr)

private lemma finite_single (hN : 3 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (x : Fin N → ℝ) (b : OrthonormalBasis (Fin N) ℝ (E N))
    {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) (k : Fin N) :
    (∫⁻ y, factor (r k • b k) (x k) (a k) y ∂sphereProbability N) < ⊤ := by
  let c := fun i => if i = k then a k else 0
  have hc (i : Fin N) : 0 ≤ c i := by
    unfold c
    split
    · exact (ha k).1.le
    · exact le_rfl
  have hp (i j : Fin N) (hij : i ≠ j) : c i + c j < 1 := by
    have := (ha k).2
    unfold c
    split_ifs <;> grind
  have he (y : E N) : (∏ i, factor (r i • b i) (x i) (c i) y) =
      factor (r k • b k) (x k) (a k) y := by
    rw [Finset.prod_eq_single k]
    · simp [c]
    · intro j _ hj
      simp [factor, c, hj]
    · simp
  simpa only [he] using finite_product hN hc hp x b hr

private lemma positive_single (hN : 3 ≤ N) (e : E N) (x a : ℝ) (ha : 0 < a) :
    0 < ∫⁻ y, factor e x a y ∂sphereProbability N := by
  have hm : Measurable (factor e x a) := by unfold factor; fun_prop
  have hs : Function.support (factor e x a) = univ := by
    ext y
    simp [Function.mem_support, factor, ENNReal.rpow_eq_zero_iff, ha.not_gt]
  rw [lintegral_pos_iff_support hm, hs, probability hN]
  exact zero_lt_one

end
end OMA.S_mo_442056_c2

open OMA.S_mo_442056_c2

theorem OMA.solution : type_of% @OMA.S_mo_442056_c2.main := by
  intro N hN b r x a hr _hx ha hp
  let A := ∫⁻ y, ∏ i, factor (r i • b i) (x i) (a i) y ∂sphereProbability N
  let B := ∏ i, ∫⁻ y, factor (r i • b i) (x i) (a i) y ∂sphereProbability N
  have hA : A < ⊤ := finite_product hN (fun i => (ha i).1.le) hp x b hr
  have hB : B ≠ ⊤ := ENNReal.prod_ne_top fun i _ => (finite_single hN ha x b hr i).ne
  have hb : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (positive_single hN (r i • b i) (x i) (a i) (ha i).1).ne'
  have hf := ENNReal.div_ne_top hA.ne hb
  refine ⟨1, le_rfl, by norm_num, (A / B).toReal + 1, by positivity, ?_, ?_⟩
  · simpa only [one_mul] using finite_single hN ha x b hr
  · simp only [one_mul, div_one, ENNReal.rpow_one]
    change A ≤ ENNReal.ofReal ((A / B).toReal + 1) * B
    exact (ENNReal.div_mul_cancel hb hB (b := A)).symm.trans_le
      (mul_le_mul_left ((ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).mpr
        (le_add_of_nonneg_right zero_le_one)) B)
