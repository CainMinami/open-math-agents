import OMAStatements.S_mo_234844_c2

open Set MeasureTheory Filter
open scoped Topology
open OMA.S_mo_234844_c2

namespace SpatialBellman

variable {n : ℕ} {u v g : Field n} {L : Lag n} {K B : Set (Cross n)}
  {a b s t r : ℝ}

private def Regular (u : Field n) (t : ℝ) : Prop :=
  ∃ v : Field n, ContDiff ℝ 1 v ∧ traceAt u =ᶠ[𝓝 t] traceAt v

private lemma left_trace (u v : Field n) (hst : s < t) :
    traceAt (joinAt t u v) =ᶠ[𝓝 s] traceAt u := by
  filter_upwards [gt_mem_nhds hst] with p hp
  funext y
  exact if_pos (le_of_lt hp)

private lemma right_trace (u v : Field n) (hts : t < s) :
    traceAt (joinAt t u v) =ᶠ[𝓝 s] traceAt v := by
  filter_upwards [lt_mem_nhds hts] with p hp
  funext y
  exact if_neg (not_le_of_gt hp)

private lemma regular_off_finite (hu : SlabC1 u) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ t ∉ F, Regular u t := by
  induction hu with
  | smooth h => exact ⟨∅, finite_empty, fun _ _ => ⟨_, h, EventuallyEq.rfl⟩⟩
  | @join u v t _ _ _ iu iv =>
    obtain ⟨F, hf, hu⟩ := iu
    obtain ⟨G, hg, hv⟩ := iv
    refine ⟨insert t (F ∪ G), (hf.union hg).insert t, ?_⟩
    intro s hs
    simp only [mem_insert_iff, mem_union, not_or] at hs
    rcases lt_or_gt_of_ne hs.1 with h | h
    · obtain ⟨w, hw, he⟩ := hu s hs.2.1
      exact ⟨w, hw, (left_trace u v h).trans he⟩
    · obtain ⟨w, hw, he⟩ := hv s hs.2.2
      exact ⟨w, hw, (right_trace u v h).trans he⟩

private lemma local_eq (h : traceAt u =ᶠ[𝓝 t] traceAt v) (y : Cross n) :
    u =ᶠ[𝓝 (t, y)] v := by
  have hf : Tendsto (@Prod.fst ℝ (Cross n)) (𝓝 (t, y)) (𝓝 t) :=
    continuous_fst.continuousAt
  filter_upwards [hf.eventually h] with x hx
  exact congrFun hx x.2

private lemma density_eq (L : Lag n) (h : traceAt u =ᶠ[𝓝 t] traceAt v) (y : Cross n) :
    density L u (t, y) = density L v (t, y) := by
  have he := local_eq h y
  unfold density
  rw [he.eq_of_nhds, he.fderiv_eq]

private lemma smooth_density (hL : Continuous L) (hu : ContDiff ℝ 1 u) :
    Continuous (density L u) :=
  hL.comp (continuous_id.prodMk (hu.continuous.prodMk (hu.continuous_fderiv one_ne_zero)))

/- 在拼接处忽略一张零测截面。实际被积函数仍然由整个场的导数定义。 -/
private lemma finite_action (hL : Continuous L) (hK : IsCompact K) (hu : SlabC1 u)
    (a b : ℝ) : IntegrableOn (density L u) (Ioc a b ×ˢ K) := by
  classical
  induction hu with
  | smooth h =>
    exact ((smooth_density hL h).continuousOn.integrableOn_compact
      ((isCompact_Icc (a := a) (b := b)).prod hK)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
  | @join u v t _ _ _ iu iv =>
    let S : Set (Space n) := {x | x.1 ≤ t}
    have hs : MeasurableSet S := measurable_fst measurableSet_Iic
    have he : ∀ᵐ x : Space n, x.1 ≠ t := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ p : ℝ, p ≠ t by simp [ae_iff])
    have hpiece : Integrable (S.piecewise (density L u) (density L v))
        (volume.restrict (Ioc a b ×ˢ K)) :=
      Integrable.piecewise hs (Integrable.integrableOn iu) (Integrable.integrableOn iv)
    apply hpiece.congr
    filter_upwards [ae_restrict_of_ae he] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [piecewise_eq_of_mem _ _ _ (show x ∈ S from h.le)]
      exact (density_eq L (left_trace u v h) x.2).symm
    · rw [piecewise_eq_of_notMem _ _ _ (show x ∉ S from not_le.mpr h)]
      exact (density_eq L (right_trace u v h) x.2).symm

private noncomputable def sectionCost (L : Lag n) (K : Set (Cross n)) (u : Field n)
    (t : ℝ) : ℝ := ∫ y in K, density L u (t, y)

private lemma section_eq (L : Lag n) (K : Set (Cross n))
    (h : traceAt u =ᶠ[𝓝 t] traceAt v) :
    sectionCost L K u t = sectionCost L K v t := by
  unfold sectionCost
  simp_rw [density_eq L h]

private lemma section_cont (hL : Continuous L) (hK : IsCompact K) (h : Regular u t) :
    ContinuousAt (sectionCost L K u) t := by
  obtain ⟨v, hv, he⟩ := h
  have hc : Continuous (sectionCost L K v) :=
    continuous_parametric_integral_of_continuous (f := fun r y => density L v (r, y))
      (smooth_density hL hv) hK
  apply hc.continuousAt.congr
  filter_upwards [eventually_eventually_nhds.mpr he] with s hs
  exact (section_eq L K hs).symm

private lemma sec_integrable (hL : Continuous L) (hK : IsCompact K)
    (hu : SlabC1 u) (a b : ℝ) : IntegrableOn (sectionCost L K u) (Ioc a b) := by
  have hi := finite_action hL hK hu a b
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

private lemma sec_interval (hL : Continuous L) (hK : IsCompact K) (hu : SlabC1 u)
    (a b : ℝ) : IntervalIntegrable (sectionCost L K u) volume a b :=
  ⟨sec_integrable hL hK hu a b, sec_integrable hL hK hu b a⟩

private lemma sliced (hL : Continuous L) (hK : IsCompact K)
    (hu : SlabC1 u) (hst : s ≤ t) :
    action L K s t u = ∫ p in s..t, sectionCost L K u p := by
  have hi := finite_action hL hK hu s t
  rw [Measure.volume_eq_prod] at hi
  rw [action, Measure.volume_eq_prod, setIntegral_prod _ hi,
    intervalIntegral.integral_of_le hst]
  rfl

private lemma split_action (hL : Continuous L) (hK : IsCompact K)
    (hu : SlabC1 u) (hrs : r ≤ s) (hst : s ≤ t) :
    action L K r t u = action L K r s u + action L K s t u := by
  rw [sliced hL hK hu (hrs.trans hst), sliced hL hK hu hrs, sliced hL hK hu hst,
    intervalIntegral.integral_add_adjacent_intervals (sec_interval hL hK hu r s)
      (sec_interval hL hK hu s t)]

private lemma join_action (hL : Continuous L) (hK : IsCompact K)
    (hu : SlabC1 u) (hv : SlabC1 v) (he : traceAt u t = traceAt v t)
    (hst : s ≤ t) (htb : t ≤ b) :
    action L K s b (joinAt t u v) = action L K s t u + action L K t b v := by
  have hj := SlabC1.join t hu hv he
  rw [split_action hL hK hj hst htb, sliced hL hK hj hst, sliced hL hK hj htb,
    sliced hL hK hu hst, sliced hL hK hv htb]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr_Ioo_of_le hst fun _ hp =>
      section_eq L K (left_trace u v hp.2))
    (intervalIntegral.integral_congr_Ioo_of_le htb fun _ hp =>
      section_eq L K (right_trace u v hp.1))

private lemma accumulated_derivative (hL : Continuous L) (hK : IsCompact K)
    (hu : SlabC1 u) (hr : Regular u t) (hat : a < t) :
    HasDerivAt (fun s => action L K a s u) (sectionCost L K u t) t := by
  have hm : StronglyMeasurableAtFilter (sectionCost L K u) (𝓝 t) volume :=
    ⟨Ioc a (t + 1), Ioc_mem_nhds hat (by linarith),
      (sec_integrable hL hK hu a (t + 1)).aestronglyMeasurable⟩
  apply (intervalIntegral.integral_hasDerivAt_right
    (sec_interval hL hK hu a t) hm (section_cont hL hK hr)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with s hs
  exact sliced hL hK hu (le_of_lt hs)

private lemma join_mem (hu : u ∈ admissible a b B g) (hv : v ∈ admissible a b B g)
    (he : traceAt u t = traceAt v t) :
    joinAt t u v ∈ admissible a b B g := by
  refine ⟨.join t hu.1 hv.1 he, ?_⟩
  intro x hx
  unfold joinAt
  split
  · exact hu.2 hx
  · exact hv.2 hx

private lemma join_trace_le (u v : Field n) (hst : s ≤ t) :
    traceAt (joinAt t u v) s = traceAt u s := by
  funext y
  exact if_pos hst

private lemma terminal_zero {A : Set (Field n)} (hu : u ∈ A) (L : Lag n)
    (K : Set (Cross n)) (b : ℝ) :
    value L K b A b (traceAt u b) = 0 := by
  have hn : (fiber A b (traceAt u b)).Nonempty := ⟨u, hu, rfl⟩
  have h : action L K b b = fun _ => 0 := by
    funext v
    simp [action]
  rw [value, h, hn.image_const, csInf_singleton]

section Principle

variable (hL : Continuous L) (hK : IsCompact K)
  (hbd : BddBelow (action L K a b '' admissible a b B g))
include hL hK hbd

/- 从整体下界推出每个可达截面的剩余代价有下界，无须在各子问题上另作假设。 -/
private lemma value_le (hu : u ∈ admissible a b B g) (has : a ≤ s) (hsb : s ≤ b) :
    value L K b (admissible a b B g) s (traceAt u s) ≤ action L K s b u := by
  obtain ⟨m, hm⟩ := hbd
  unfold value
  refine csInf_le ?_ ⟨u, ⟨hu, rfl⟩, rfl⟩
  refine ⟨m - action L K a s u, ?_⟩
  rintro _ ⟨v, ⟨hv, he⟩, rfl⟩
  have hj : m ≤ action L K a b (joinAt s u v) :=
    hm ⟨_, join_mem hu hv he.symm, rfl⟩
  rw [join_action hL hK hu.1 hv.1 he.symm has hsb] at hj
  exact sub_le_iff_le_add'.mpr hj

private lemma bellman_le (hu : u ∈ admissible a b B g)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    value L K b (admissible a b B g) s (traceAt u s) ≤
    action L K s t u + value L K b (admissible a b B g) t (traceAt u t) := by
  rw [← sub_le_iff_le_add']
  unfold value
  refine le_csInf ⟨_, u, ⟨hu, rfl⟩, rfl⟩ ?_
  rintro _ ⟨v, ⟨hv, he⟩, rfl⟩
  have hj := value_le hL hK hbd (join_mem hu hv he.symm) has (hst.trans htb)
  rw [join_trace_le u v hst, join_action hL hK hu.1 hv.1 he.symm hst htb] at hj
  exact sub_le_iff_le_add'.mpr hj

private lemma recursion (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (q : Profile n)
    (hn : (fiber (admissible a b B g) s q).Nonempty) :
    value L K b (admissible a b B g) s q =
      sInf ((fun v => action L K s t v +
        value L K b (admissible a b B g) t (traceAt v t)) ''
          fiber (admissible a b B g) s q) := by
  have hl : ∀ z ∈ (fun v => action L K s t v +
      value L K b (admissible a b B g) t (traceAt v t)) '' fiber (admissible a b B g) s q,
      value L K b (admissible a b B g) s q ≤ z := by
    rintro _ ⟨v, ⟨hv, rfl⟩, rfl⟩
    exact bellman_le hL hK hbd hv has hst htb
  refine le_antisymm (le_csInf (hn.image _) hl) (le_csInf (hn.image _) ?_)
  rintro _ ⟨v, ⟨hv, he⟩, rfl⟩
  rw [split_action hL hK hv.1 hst htb]
  exact (csInf_le ⟨_, hl⟩ ⟨v, ⟨hv, he⟩, rfl⟩).trans
    (add_le_add_right (value_le hL hK hbd hv (has.trans hst) htb) _)

private lemma optimal_iff (hab : a ≤ b) (hu : u ∈ admissible a b B g) :
    IsMinOn (action L K a b) (admissible a b B g) u ↔
    ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
    value L K b (admissible a b B g) s (traceAt u s) =
      action L K s t u + value L K b (admissible a b B g) t (traceAt u t) := by
  constructor
  · intro hmin s t has hst htb
    have h₀ : action L K a b u ≤ value L K b (admissible a b B g) a (traceAt u a) := by
      unfold value
      refine le_csInf ⟨_, u, ⟨hu, rfl⟩, rfl⟩ ?_
      rintro _ ⟨v, ⟨hv, _⟩, rfl⟩
      exact isMinOn_iff.mp hmin v hv
    have h₁ := bellman_le hL hK hbd hu le_rfl has (hst.trans htb)
    have h₂ := value_le hL hK hbd hu (has.trans hst) htb
    rw [split_action hL hK hu.1 has (hst.trans htb), split_action hL hK hu.1 hst htb] at h₀
    refine le_antisymm (bellman_le hL hK hbd hu has hst htb) ?_
    linarith only [h₀, h₁, h₂]
  · intro he
    have h₀ := he a b le_rfl hab le_rfl
    rw [terminal_zero hu, add_zero] at h₀
    apply isMinOn_iff.mpr
    intro v hv
    have heq : traceAt u a = traceAt v a := by
      funext y
      exact (hu.2 (x := (a, y)) (Or.inl rfl)).trans (hv.2 (Or.inl rfl)).symm
    rw [← h₀, heq]
    exact value_le hL hK hbd hv le_rfl hab

end Principle

private lemma add_smooth (hu : SlabC1 u) (hv : ContDiff ℝ 1 v) :
    SlabC1 (u + v) := by
  induction hu with
  | smooth h => exact .smooth (h.add hv)
  | @join u z t _ _ he iu iz =>
    have hj : joinAt t u z + v = joinAt t (u + v) (z + v) := by
      funext x
      simp only [joinAt, Pi.add_apply]
      split <;> rfl
    rw [hj]
    apply SlabC1.join t iu iz
    funext y
    exact congrArg (· + v (t, y)) (congrFun he y)

private lemma regular_add (hu : Regular u t) (hv : ContDiff ℝ 1 v) : Regular (u + v) t := by
  obtain ⟨z, hz, he⟩ := hu
  refine ⟨z + v, hz.add hv, ?_⟩
  filter_upwards [he] with s hs
  funext y
  exact congrArg (· + v (s, y)) (congrFun hs y)

private noncomputable def tilt (t : ℝ) (w : Profile n) : Field n :=
  fun x => (x.1 - t) * w x.2

private lemma smooth_tilt (t : ℝ) {w : Profile n} (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (tilt t w) :=
  (contDiff_fst.sub contDiff_const).mul (hw.comp contDiff_snd)

/- 在正则截面计算任意法向扰动的完整空间导数。 -/
private lemma tilted_section (L : Lag n) (K : Set (Cross n)) (hr : Regular u t)
    {w : Profile n} (hw : ContDiff ℝ 1 w) :
    sectionCost L K (u + tilt t w) t = sliceCost L K u t w := by
  obtain ⟨z, hz, he⟩ := hr
  unfold sectionCost sliceCost
  apply integral_congr_ae
  filter_upwards with y
  have hd : DifferentiableAt ℝ u (t, y) :=
    (hz.differentiable one_ne_zero (t, y)).congr_of_eventuallyEq (local_eq he y)
  have h₁ : HasFDerivAt (fun x : Space n => x.1 - t)
      (ContinuousLinearMap.fst ℝ ℝ (Cross n)) (t, y) :=
    hasFDerivAt_fst.sub_const t
  have h₂ : DifferentiableAt ℝ (fun x : Space n => w x.2) (t, y) :=
    ((hw.comp contDiff_snd).differentiable one_ne_zero) (t, y)
  have h₃ : HasFDerivAt (tilt t w) (w y • ContinuousLinearMap.fst ℝ ℝ (Cross n)) (t, y) := by
    apply (h₁.mul h₂.hasFDerivAt).congr_fderiv
    simp
  rw [density, (hd.hasFDerivAt.add h₃).fderiv]
  simp [tilt]

/- 光滑截断使线性扰动在两端消失，在目标截面附近则保持原样。 -/
private lemma competitor (hu : u ∈ admissible a b B g) (ht : t ∈ Ioo a b)
    (hr : Regular u t) {w : Profile n} (hw : ContDiff ℝ 1 w) (hwB : EqOn w 0 B) :
    ∃ v ∈ admissible a b B g, Regular v t ∧
      traceAt v =ᶠ[𝓝 t] fun s => traceAt u s + (s - t) • w := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
  let χ : ContDiffBump t := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let p : Field n := fun x => χ x.1 * tilt t w x
  have hp : ContDiff ℝ 1 p :=
    ((χ.contDiff (n := 1)).comp contDiff_fst).mul (smooth_tilt t hw)
  have hout : ∀ s ∉ Ioo a b, χ s = 0 := by
    intro s hs
    apply χ.zero_of_le_dist
    exact le_of_not_gt (fun h => hs (hsub h))
  refine ⟨u + p, ⟨add_smooth hu.1 hp, ?_⟩, regular_add hr hp, ?_⟩
  · intro x hx
    have hux := hu.2 hx
    have hpx : p x = 0 := by
      rcases hx with ha | hb | hy
      · simp [p, ha, hout a (by simp)]
      · simp [p, hb, hout b (by simp)]
      · simp [p, tilt, hwB hy]
    rw [Pi.add_apply, hux, hpx, add_zero]
  · filter_upwards [χ.eventuallyEq_one] with s hs
    change χ s = 1 at hs
    funext y
    simp [traceAt, p, tilt, hs]

/- 将有限增量的 Bellman 不等式除以正的截面间距。
只需对累积代价求导，无需假定竞争场上的值函数可微。 -/
private lemma lower_rate {f J : ℝ → ℝ} {c : ℝ}
    (hd : HasDerivAt J c t) (hle : ∀ᶠ s in 𝓝[>] t, J t + f t ≤ J s + f s) :
    0 ≤ liminf (fun s => ((slope f t s + c : ℝ) : EReal)) (𝓝[>] t) := by
  have ht : Tendsto (fun s => ((-slope J t s + c : ℝ) : EReal)) (𝓝[>] t) (𝓝 0) := by
    have hs := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).neg.add_const c
    simpa using EReal.tendsto_coe.mpr hs
  refine le_trans ht.liminf_eq.ge (liminf_le_liminf ?_)
  filter_upwards [hle, self_mem_nhdsWithin] with s h hs
  have hst : t < s := hs
  apply EReal.coe_le_coe_iff.mpr
  simp only [slope_def_field, ← neg_div]
  exact add_le_add_left (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hst.le)) c

private lemma rate_eq_zero {V : ℝ → Profile n → ℝ}
    (hd : HasDerivAt (fun s => V s (traceAt u s)) (-sliceCost L K u t 0) t) :
    bellmanRate V L K u t 0 = 0 := by
  unfold bellmanRate
  apply Tendsto.liminf_eq
  have h := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).add_const (sliceCost L K u t 0)
  simpa using EReal.tendsto_coe.mpr h

section Differential
variable (hL : Continuous L) (hK : IsCompact K)
  (hbd : BddBelow (action L K a b '' admissible a b B g))
include hL hK hbd

private lemma rate_nonneg (hu : u ∈ admissible a b B g) (ht : t ∈ Ioo a b)
    (hr : Regular u t) {w : Profile n} (hw : ContDiff ℝ 1 w) (hwB : EqOn w 0 B) :
    0 ≤ bellmanRate (value L K b (admissible a b B g)) L K u t w := by
  obtain ⟨v, hv, hreg, he⟩ := competitor hu ht hr hw hwB
  have htrace : traceAt v =ᶠ[𝓝 t] traceAt (u + tilt t w) := he
  have hd := accumulated_derivative hL hK hv.1 hreg ht.1
  rw [section_eq L K htrace, tilted_section L K hr hw] at hd
  unfold bellmanRate
  apply lower_rate hd
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2), self_mem_nhdsWithin] with s hs hsb hts
  have h₁ := bellman_le hL hK hbd hv ht.1.le (le_of_lt hts) (le_of_lt hsb)
  rw [he.eq_of_nhds, hs] at h₁
  rw [split_action hL hK hv.1 ht.1.le (le_of_lt hts), add_assoc]
  exact add_le_add_right h₁ _

private lemma opt_derivative (hu : u ∈ admissible a b B g)
    (hmin : IsMinOn (action L K a b) (admissible a b B g) u)
    (ht : t ∈ Ioo a b) (hr : Regular u t) :
    HasDerivAt (fun s => value L K b (admissible a b B g) s (traceAt u s))
      (-sliceCost L K u t 0) t := by
  have hd := accumulated_derivative hL hK hu.1 hr ht.1
  have hzero : sliceCost L K u t 0 = sectionCost L K u t := by
    simp [sliceCost, sectionCost, density]
  rw [hzero]
  have he := (optimal_iff hL hK hbd (ht.1.trans ht.2).le hu).mp hmin
  apply (hd.const_sub (value L K b (admissible a b B g) a (traceAt u a))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact eq_sub_of_add_eq' (he a s le_rfl hs.1.le hs.2.le).symm

end Differential

end SpatialBellman

open SpatialBellman

theorem OMA.solution : type_of% @OMA.S_mo_234844_c2.main := by
  intro n L K B a b g hL hK hab A V _ hbd
  refine ⟨fun _ _ has hst htb q hn => recursion hL hK hbd has hst htb q hn,
    fun _ hu => optimal_iff hL hK hbd hab.le hu, ?_⟩
  intro u hu hmin
  obtain ⟨F, hF, hreg⟩ := regular_off_finite hu.1
  refine ⟨F, hF, ?_⟩
  intro t ht htf
  have hr := hreg t htf
  have hd := opt_derivative hL hK hbd hu hmin ht hr
  refine ⟨hd, ⟨0, ⟨contDiff_const, by intro y hy; rfl⟩, rate_eq_zero hd⟩, ?_⟩
  rintro _ ⟨w, ⟨hw, hwB⟩, rfl⟩
  exact rate_nonneg hL hK hbd hu ht hr hw hwB
