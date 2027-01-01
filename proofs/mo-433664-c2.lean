import OMAStatements.S_mo_433664_c2

/-!
取 μ = 0，σ = 1，X = W。用两个分离时间段之间的独立高斯增量排除
最大值在两段上相同的情形，再在可数稠密集上构造可测的最大时刻 ξ。

设 M 为累计最大值。若 ξ 在 [0,T] 上有连续密度，则 P(ξ ≥ T-h) ≤ C h。
由增量的平稳性，对每个 s ≥ T，P(M(s+h) > M(s)) 也至多为 C h。
因此，把 [T,T+1] 等分成 n 格后，M 严格增长的格数的期望一致有界。
由 Fatou 引理，这个格数的下极限几乎处处有限。路径的一致连续性于是给出
M(T+1) = M(T) 几乎处处成立，与独立高斯增量能突破先前纪录矛盾。
-/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_433664_c2

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

/- 先用可数稠密集定义最大值，以便在乘积可测空间上比较路径分布。 -/

def peak (t : ℝ≥0) (p : ℝ≥0 → ℝ) : ℝ :=
  ⨆ n : ℕ, p (denseSeq (Iic t) n)

lemma peak_meas (t : ℝ≥0) : Measurable (peak t) :=
  Measurable.iSup fun _ ↦ measurable_pi_apply _

lemma compact_Iic_nn (t : ℝ≥0) : IsCompact (Iic t) := by
  rw [← Icc_bot]
  exact isCompact_Icc

lemma peak_spec {p : ℝ≥0 → ℝ} (hp : Continuous p) (t : ℝ≥0) :
    (∀ x ≤ t, p x ≤ peak t p) ∧ ∃ x ≤ t, p x = peak t p := by
  obtain ⟨x, hx, hmax⟩ := (compact_Iic_nn t).exists_isMaxOn
    ⟨t, mem_Iic.mpr le_rfl⟩ hp.continuousOn
  have hle (n : ℕ) : p (denseSeq (Iic t) n) ≤ p x := hmax (denseSeq (Iic t) n).property
  have hbound : ∀ y ≤ t, p y ≤ peak t p := by
    intro y hy
    refine (denseRange_denseSeq (Iic t)).induction_on
      (p := fun z ↦ p z ≤ peak t p) ⟨y, hy⟩
      (isClosed_le (hp.comp continuous_subtype_val) continuous_const) ?_
    have hb : BddAbove (range fun i : ℕ ↦ p (denseSeq (Iic t) i)) := by
      refine ⟨p x, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hle i
    exact fun n ↦ le_ciSup hb n
  exact ⟨hbound, x, hx, le_antisymm (hbound x hx) (ciSup_le hle)⟩

def future (s : ℝ≥0) (p : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := p (s + t) - p s

lemma future_cont {p : ℝ≥0 → ℝ} (hp : Continuous p) (s : ℝ≥0) :
    Continuous (future s p) := by unfold future; fun_prop

omit [IsProbabilityMeasure P] in
lemma past_indep (hW : IsBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t)
    {f : (ℝ≥0 → ℝ) → ℝ} (hf : Measurable f) :
    IndepFun (fun ω ↦ peak s (W · ω) - W t ω) (fun ω ↦ f (future t (W · ω))) P := by
  let g : (Iic t → ℝ) → ℝ := fun p ↦
    (⨆ i : ℕ, p ⟨(denseSeq (Iic s) i).val, le_trans (denseSeq (Iic s) i).property hst⟩) -
      p ⟨t, mem_Iic.mpr le_rfl⟩
  have hg : Measurable g :=
    (Measurable.iSup fun i : ℕ ↦ measurable_pi_apply
      (⟨(denseSeq (Iic s) i).val, le_trans (denseSeq (Iic s) i).property hst⟩ : Iic t)).sub
        (measurable_pi_apply (⟨t, mem_Iic.mpr le_rfl⟩ : Iic t))
  exact (hW.indepFun_shift t).symm.comp hg hf

lemma path_meas (hm : ∀ t, Measurable (W t)) :
    Measurable (fun ω ↦ (W · ω)) := measurable_pi_lambda _ hm

lemma indep_ae {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) {q : ℝ × ℝ → Prop} (hq : MeasurableSet {z | q z}) :
    (∀ᵐ ω ∂P, q (X ω, Y ω)) ↔ ∀ᵐ x ∂P.map X, ∀ᵐ y ∂P.map Y, q (x,y) := by
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hy.aemeasurable
  rw [← ae_map_iff (hx.prodMk hy).aemeasurable hq,
    hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    Measure.ae_prod_iff_ae_ae hq]

lemma indep_ne {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) (hat : ∀ a, ∀ᵐ ω ∂P, Y ω ≠ a) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  apply (indep_ae hx hy hi (q := fun z ↦ z.1 ≠ z.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact ae_of_all _ fun x ↦ (ae_map_iff hy.aemeasurable
    (p := fun y ↦ x ≠ y) (measurableSet_eq_fun measurable_const measurable_id).compl).mpr
      ((hat x).mono fun _ h ↦ Ne.symm h)

/- 一段非退化高斯增量使早期最大值与稍晚时刻的差没有原子。 -/
lemma gap_atomless (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s < t) (a : ℝ) :
    ∀ᵐ ω ∂P, peak s (W · ω) - W t ω ≠ a := by
  have hi := past_indep hW (le_refl s) (measurable_pi_apply (t - s))
  have hj : IndepFun (fun ω ↦ peak s (W · ω) - W s ω - a)
      (fun ω ↦ W t ω - W s ω) P := by
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, future, add_tsub_cancel_of_le hst.le] using
      hi.comp (measurable_id.sub (measurable_const (a := a))) measurable_id
  have hat (c : ℝ) : ∀ᵐ ω ∂P, W t ω - W s ω ≠ c := by
    have h := (hW.shift s).hasLaw_eval (t - s)
    simp only [add_tsub_cancel_of_le hst.le] at h
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [h.measure_eq (p := fun x ↦ x = c) (measurableSet_singleton c)]
    exact gaussianReal_absolutelyContinuous _ (tsub_pos_of_lt hst).ne' (measure_singleton c)
  have hx : Measurable (fun ω ↦ peak s (W · ω) - W s ω - a) :=
    (((peak_meas s).comp (path_meas hm)).sub (hm s)).sub measurable_const
  filter_upwards [indep_ne hx ((hm t).sub (hm s)) hj hat] with ω h
  change peak s (W · ω) - W s ω - a ≠ W t ω - W s ω at h
  exact fun he ↦ h (by linarith)

lemma new_record (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (T : ℝ≥0) : ¬ ∀ᵐ ω ∂P, W (T+1) ω ≤ peak T (W · ω) := by
  intro h
  have hi := past_indep hW (le_refl T) (measurable_pi_apply (1 : ℝ≥0))
  have hx := ((peak_meas T).comp (path_meas hm)).sub (hm T)
  have hy := (hm (T+1)).sub (hm T)
  have hj := (indep_ae hx hy hi (q := fun z ↦ z.2 ≤ z.1)
    (measurableSet_le measurable_snd measurable_fst)).mp
    (h.mono fun ω hw ↦ sub_le_sub_right hw (W T ω))
  have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  obtain ⟨x, hx'⟩ := hj.exists
  change ∀ᵐ y ∂P.map (fun ω ↦ W (T+1) ω - W T ω), y ≤ x at hx'
  rw [((hW.shift T).hasLaw_eval 1).map_eq, ae_iff] at hx'
  have hz : volume (Ioi x) = 0 := gaussianReal_absolutelyContinuous' _ one_ne_zero
    (by simp only [not_le] at hx'; exact hx')
  simp at hz

lemma split_ne (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (T : ℝ≥0) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ ω ∂P, peak a (W · ω) - W b ω ≠ peak (T-b) (future b (W · ω)) := by
  have hi := past_indep hW hab.le (peak_meas (T-b))
  have hm' : Measurable (fun ω ↦ peak (T-b) (future b (W · ω))) :=
    (peak_meas _).comp (measurable_pi_lambda _ fun t ↦ (hm (b+t)).sub (hm b))
  exact (indep_ne hm' (((peak_meas a).comp (path_meas hm)).sub (hm b)) hi.symm
    (gap_atomless hW hm hab)).mono fun _ h ↦ Ne.symm h

lemma between_nn {x y : ℝ≥0} (h : x < y) : ∃ n, denseSeq ℝ≥0 n ∈ Ioo x y :=
  (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)

lemma unique_peak (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ≥0, x ≤ T → y ≤ T →
      W x ω = peak T (W · ω) → W y ω = peak T (W · ω) → x = y := by
  have hall : ∀ᵐ ω ∂P, ∀ i j : ℕ, denseSeq ℝ≥0 i < denseSeq ℝ≥0 j →
      peak (denseSeq ℝ≥0 i) (W · ω) - W (denseSeq ℝ≥0 j) ω ≠
        peak (T - denseSeq ℝ≥0 j) (future (denseSeq ℝ≥0 j) (W · ω)) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases h : denseSeq ℝ≥0 i < denseSeq ℝ≥0 j
    · exact (split_ne hW hm T h).mono fun _ hw _ ↦ hw
    · exact ae_of_all _ fun _ hij ↦ (h hij).elim
  filter_upwards [hW.cont, hall] with ω hc hw
  have exclude (x y : ℝ≥0) (hy : y ≤ T) (hx' : W x ω = peak T (W · ω))
      (hy' : W y ω = peak T (W · ω)) (hxy : x < y) : False := by
    obtain ⟨i, hxi, hiy⟩ := between_nn hxy
    obtain ⟨j, hij, hjy⟩ := between_nn hiy
    let a := denseSeq ℝ≥0 i
    let b := denseSeq ℝ≥0 j
    have hbt : b ≤ T := hjy.le.trans hy
    have hat : a ≤ T := hij.le.trans hbt
    apply hw i j hij
    obtain ⟨h₁, u, hu, eu⟩ := peak_spec hc a
    obtain ⟨h₂, v, hv, ev⟩ := peak_spec (future_cont hc b) (T-b)
    have hu' := (peak_spec hc T).1 u (hu.trans hat)
    have hv' := (peak_spec hc T).1 (b+v) (by
      rw [add_comm]; exact (le_tsub_iff_right hbt).mp hv)
    have h₃ := h₁ x hxi.le
    have h₄ := h₂ (y-b) (tsub_le_tsub_right hy b)
    unfold future at h₄ ev
    rw [add_tsub_cancel_of_le hjy.le] at h₄
    change peak a (W · ω) - W b ω = peak (T-b) (future b (W · ω))
    unfold future
    linarith only [hx', hy', eu, ev, hu', hv', h₃, h₄]
  intro x y hx hy hx' hy'
  exact le_antisymm (le_of_not_gt (exclude y x hx hy' hx'))
    (le_of_not_gt (exclude x y hy hx' hy'))

/-- 在稠密时间集上寻找累计最大值已经等于最终最大值的时刻，取其下确界。 -/
def firstPeak (T : ℝ≥0) (p : ℝ≥0 → ℝ) : ℝ≥0 :=
  ⨅ n : ℕ, if peak (min (denseSeq ℝ≥0 n) T) p = peak T p then denseSeq ℝ≥0 n else T

lemma firstPeak_meas (T : ℝ≥0) : Measurable (firstPeak T) :=
  Measurable.iInf fun _ ↦ Measurable.ite (measurableSet_eq_fun (peak_meas _) (peak_meas _))
    measurable_const measurable_const

lemma firstPeak_spec (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (T : ℝ≥0) :
    UniqueMaximumTime P W T (fun ω ↦ firstPeak T (W · ω)) := by
  filter_upwards [hW.cont, unique_peak hW hm T] with ω hc hu
  obtain ⟨hle, x, hx, ex⟩ := peak_spec hc T
  have he : firstPeak T (W · ω) = x := by
    apply le_antisymm
    · by_contra! hn
      obtain ⟨i, hi, hi'⟩ := between_nn hn
      have hq : peak (min (denseSeq ℝ≥0 i) T) (W · ω) = peak T (W · ω) := by
        obtain ⟨h, y, hy, ey⟩ := peak_spec hc (min (denseSeq ℝ≥0 i) T)
        exact le_antisymm (ey ▸ hle y (le_min_iff.mp hy).2)
          (ex ▸ h x (le_min hi.le hx))
      apply hi'.not_ge
      unfold firstPeak
      exact (ciInf_le (OrderBot.bddBelow _) i).trans (by rw [if_pos hq])
    · refine le_ciInf fun i ↦ ?_
      split_ifs with h
      · obtain ⟨y, hy, ey⟩ := (peak_spec hc (min (denseSeq ℝ≥0 i) T)).2
        have e := hu x y hx (le_min_iff.mp hy).2 ex (ey.trans h)
        exact e.symm ▸ (le_min_iff.mp hy).1
      · exact hx
  rw [he]
  exact ⟨hx, fun s hs ↦ (hle s hs).trans_eq ex.symm, fun s hs e ↦ hu s x hs hx (e.trans ex) ex⟩

omit [IsProbabilityMeasure P] in
/-- 若最大时刻有连续密度，落在最后 h 个时间单位内的概率至多为 C h。 -/
lemma tail_bound {T : ℝ≥0} {ξ : Ω → ℝ≥0} (hm : Measurable ξ)
    (hd : ContinuousDensity P T ξ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : ℝ≥0, h ≤ T →
      P {ω | T-h ≤ ξ ω ∧ ξ ω ≤ T} ≤ C * h := by
  obtain ⟨f, hf, _, he⟩ := hd
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨ENNReal.ofReal A, ENNReal.ofReal_ne_top, fun h hh ↦ ?_⟩
  let J := Icc ((T : ℝ) - h) (T : ℝ)
  have hj : MeasurableSet J := measurableSet_Icc
  have hs : J ⊆ Icc 0 (T : ℝ) :=
    Icc_subset_Icc (sub_nonneg.mpr (show (h : ℝ) ≤ T from hh)) le_rfl
  have heq : {ω | T-h ≤ ξ ω ∧ ξ ω ≤ T} = (fun ω ↦ (ξ ω : ℝ)) ⁻¹' J := by
    ext ω
    change T-h ≤ ξ ω ∧ ξ ω ≤ T ↔ (T : ℝ) - h ≤ (ξ ω : ℝ) ∧ (ξ ω : ℝ) ≤ T
    rw [← NNReal.coe_sub hh]
    rfl
  have hm' : Measurable (fun ω ↦ (ξ ω : ℝ)) := measurable_coe_nnreal_real.comp hm
  rw [heq, ← Measure.map_apply hm' hj, he,
    withDensity_apply _ hj, Measure.restrict_restrict hj, inter_eq_self_of_subset_left hs]
  calc
    _ ≤ ∫⁻ _ in J, ENNReal.ofReal A ∂volume :=
      setLIntegral_mono' hj fun x hx ↦ ENNReal.ofReal_le_ofReal (hA ⟨x, hs hx, rfl⟩)
    _ = _ := by
      unfold J
      rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ENNReal.ofReal_coe_nnreal]

def rise (s t : ℝ≥0) : Set (ℝ≥0 → ℝ) := {p | peak s p < peak t p}

lemma rise_meas (s t : ℝ≥0) : MeasurableSet (rise s t) :=
  measurableSet_lt (peak_meas _) (peak_meas _)

lemma shift_law (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (a : ℝ≥0) :
    IdentDistrib (fun ω ↦ future a (W · ω)) (fun ω ↦ (W · ω)) P P := by
  have hf : Measurable (fun ω ↦ future a (W · ω)) :=
    measurable_pi_lambda _ fun t ↦ (hm (a+t)).sub (hm a)
  apply (identDistrib_iff_forall_finset_identDistrib
    (X := fun t ω ↦ W (a+t) ω - W a ω) (Y := W)
    hf.aemeasurable (path_meas hm).aemeasurable).mpr
  exact fun I ↦ ((hW.shift a).hasLaw I).identDistrib (hW.hasLaw I)

/- 若在 (b+T,b+h+T] 内刷新纪录，则从 b+h 开始观察的长度 T 的窗口
也在最后 h 段刷新纪录。 -/
lemma window_rise {p : ℝ≥0 → ℝ} (hp : Continuous p) (b T h : ℝ≥0) (hh : h ≤ T)
    (hr : p ∈ rise (b+T) (b+h+T)) : future (b+h) p ∈ rise (T-h) T := by
  obtain ⟨x, hx, ex⟩ := (peak_spec hp (b+h+T)).2
  have hs : b + T < x := by
    apply lt_of_not_ge
    intro hle
    exact (show peak (b+T) p < peak (b+h+T) p from hr).not_ge
      (ex.symm.trans_le ((peak_spec hp (b+T)).1 x hle))
  have ha : b+h ≤ x := (add_le_add_right hh b).trans hs.le
  have hc := future_cont hp (b+h)
  obtain ⟨y, hy, ey⟩ := (peak_spec hc (T-h)).2
  have h₁ := (peak_spec hp (b+T)).1 (b+h+y) (by
    rw [add_assoc]; exact add_le_add_right ((le_tsub_iff_left hh).mp hy) _)
  have h₂ := (peak_spec hc T).1 (x-(b+h)) (tsub_le_iff_left.mpr hx)
  change peak (T-h) (future (b+h) p) < peak T (future (b+h) p)
  rw [← ey]
  apply lt_of_lt_of_le _ h₂
  unfold future
  rw [add_tsub_cancel_of_le ha, ex]
  exact sub_lt_sub_right (lt_of_le_of_lt h₁ hr) _

lemma rise_bound (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {T : ℝ≥0} {ξ : Ω → ℝ≥0} (hξ : UniqueMaximumTime P W T ξ)
    (mξ : Measurable ξ) (hd : ContinuousDensity P T ξ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b h : ℝ≥0, h ≤ T →
      P ((fun ω ↦ (W · ω)) ⁻¹' rise (b+T) (b+h+T)) ≤ C * h := by
  obtain ⟨C, hC, hb⟩ := tail_bound mξ hd
  refine ⟨C, hC, fun b h hh ↦ ?_⟩
  calc
    _ ≤ P ((fun ω ↦ future (b+h) (W · ω)) ⁻¹' rise (T-h) T) := by
      apply measure_mono_ae
      filter_upwards [hW.cont] with ω hc using window_rise hc b T h hh
    _ = P ((fun ω ↦ (W · ω)) ⁻¹' rise (T-h) T) :=
      (shift_law hW hm _).measure_mem_eq (rise_meas _ _)
    _ ≤ P {ω | T-h ≤ ξ ω ∧ ξ ω ≤ T} := by
      apply measure_mono_ae
      filter_upwards [hW.cont, hξ] with ω hc hmax
      intro hr
      refine ⟨le_of_not_gt fun hlt ↦ ?_, hmax.1⟩
      obtain ⟨x, hx, ex⟩ := (peak_spec hc T).2
      exact (show peak (T-h) (W · ω) < peak T (W · ω) from hr).not_ge
        (ex ▸ (hmax.2.1 x hx).trans ((peak_spec hc (T-h)).1 _ hlt.le))
    _ ≤ C * h := hb h hh

/- 在 [T,T+1] 上计数。每格刷新纪录的概率至多为 C/n。 -/
def grid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) * (1 / n) + T

lemma grid_zero (T : ℝ≥0) (n : ℕ) : grid T n 0 = T := by simp [grid]

lemma grid_end (T : ℝ≥0) {n : ℕ} (hn : 0 < n) : grid T n n = T+1 := by
  unfold grid
  rw [mul_one_div_cancel (by positivity), add_comm]

lemma grid_succ (T : ℝ≥0) (n i : ℕ) :
    grid T n (i+1) = (i : ℝ≥0) * (1/n) + 1/n + T := by
  simp [grid, add_mul]

lemma grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (grid T n) := by
  intro i j hij
  unfold grid
  gcongr

def ticks (T : ℝ≥0) (n : ℕ) (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n,
    (rise (grid T n i) (grid T n (i+1))).indicator (fun _ ↦ (1 : ℝ≥0∞)) p

lemma ticks_meas (T : ℝ≥0) (n : ℕ) : Measurable (ticks T n) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator (rise_meas _ _)

omit [IsProbabilityMeasure P] in
lemma ticks_expect {T : ℝ≥0} {C : ℝ≥0∞} (hm : ∀ t, Measurable (W t))
    (hb : ∀ b h : ℝ≥0, h ≤ T →
      P ((fun ω ↦ (W · ω)) ⁻¹' rise (b+T) (b+h+T)) ≤ C * h)
    {n : ℕ} (hn : 0 < n) (hs : 1 / (n : ℝ≥0) ≤ T) :
    ∫⁻ ω, ticks T n (W · ω) ∂P ≤ C := by
  let E (i : ℕ) := (fun ω ↦ (W · ω)) ⁻¹' rise (grid T n i) (grid T n (i+1))
  have mE (i : ℕ) : MeasurableSet (E i) := (path_meas hm) (rise_meas _ _)
  change ∫⁻ ω, ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P ≤ C
  rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (mE i))]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, C * (↑(1 / (n : ℝ≥0)) : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [lintegral_indicator (mE i), setLIntegral_const, one_mul]
      unfold E
      rw [grid_succ]
      exact hb ((i : ℝ≥0)*(1/n)) _ hs
    _ = C := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
        ← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div_cancel (by positivity)]
      simp

omit [IsProbabilityMeasure P] in
lemma ticks_finite {T : ℝ≥0} (hT : 0 < T) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hm : ∀ t, Measurable (W t))
    (hb : ∀ b h : ℝ≥0, h ≤ T →
      P ((fun ω ↦ (W · ω)) ⁻¹' rise (b+T) (b+h+T)) ≤ C * h) :
    ∀ᵐ ω ∂P, liminf (fun n ↦ ticks T n (W · ω)) atTop < ∞ := by
  have hme (n : ℕ) : Measurable (fun ω ↦ ticks T n (W · ω)) :=
    (ticks_meas T n).comp (path_meas hm)
  refine ae_lt_top (Measurable.liminf hme) (ne_top_of_le_ne_top hC ?_)
  apply (lintegral_liminf_le hme).trans
  have he : ∀ᶠ n : ℕ in atTop, (∫⁻ ω, ticks T n (W · ω) ∂P) ≤ C := by
    filter_upwards [eventually_gt_atTop 0,
      tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hT)] with n hn hr
    exact ticks_expect hm hb hn hr.le
  exact liminf_le_of_le (by isBoundedDefault) fun x hx ↦
    ((hx.and he).exists.elim fun _ h ↦ h.1.trans h.2)

/-- 连续路径的累计最大值的单步增量受原路径在这一步的振幅控制。 -/
lemma peak_step {p : ℝ≥0 → ℝ} (hp : Continuous p) {s t : ℝ≥0} {ε : ℝ}
    (hosc : ∀ x : ℝ≥0, s ≤ x → x ≤ t → dist (p x) (p s) < ε) :
    ENNReal.ofReal (peak t p - peak s p) ≤ ENNReal.ofReal ε *
      (rise s t).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
  by_cases h : peak s p < peak t p
  · obtain ⟨x, hx, ex⟩ := (peak_spec hp t).2
    have hxs : s < x := lt_of_not_ge fun hh ↦
      h.not_ge (ex.symm.trans_le ((peak_spec hp s).1 x hh))
    have hd := hosc x hxs.le hx
    rw [Real.dist_eq] at hd
    rw [indicator_of_mem (show p ∈ rise s t from h), mul_one]
    exact ENNReal.ofReal_le_ofReal (by
      linarith only [ex, (abs_lt.mp hd).2, (peak_spec hp s).1 s le_rfl])
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    exact bot_le

lemma peak_mono {p : ℝ≥0 → ℝ} (hp : Continuous p) {s t : ℝ≥0} (hst : s ≤ t) :
    peak s p ≤ peak t p := by
  obtain ⟨x, hx, ex⟩ := (peak_spec hp s).2
  exact ex.symm.trans_le ((peak_spec hp t).1 x (hx.trans hst))

lemma small_increments {p : ℝ≥0 → ℝ} (hp : Continuous p) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ENNReal.ofReal (peak (T+1) p - peak T p) ≤
      ENNReal.ofReal ε * ticks T n p := by
  have hu := (compact_Iic_nn (T+1)).uniformContinuousOn_of_continuous hp.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hmesh
  let M : ℕ → ℝ := fun i ↦ peak (grid T n i) p
  have hsum : peak (T+1) p - peak T p =
      ∑ i ∈ Finset.range n, (M (i+1) - M i) := by
    rw [Finset.sum_range_sub]
    unfold M
    rw [grid_end T hn, grid_zero]
  have hpos (i : ℕ) (_ : i ∈ Finset.range n) : 0 ≤ M (i+1) - M i :=
    sub_nonneg.mpr (peak_mono hp (grid_mono T n (Nat.le_succ i)))
  rw [hsum, ENNReal.ofReal_sum_of_nonneg hpos, ticks, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ peak_step hp ?_
  intro x hx hx'
  have hi' : grid T n (i+1) ≤ T+1 :=
    (grid_mono T n (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq (grid_end T hn)
  have hxT := hx'.trans hi'
  apply hd x (mem_Iic.mpr hxT) (grid T n i) (mem_Iic.mpr (hx.trans hxT))
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx))]
  have hu' : x ≤ grid T n i + 1/(n : ℝ≥0) := by
    rw [grid_succ] at hx'
    unfold grid
    rwa [add_right_comm]
  have hu'' := NNReal.coe_le_coe.mpr hu'
  push_cast at hu''
  change (1 : ℝ) / n < δ at hmesh
  linarith only [hu'', hmesh]

/- 一旦累计最大值确有增长，沿任意越来越细的等距剖分，增长格数必趋于无穷。 -/
lemma no_growth {p : ℝ≥0 → ℝ} (hp : Continuous p) (T : ℝ≥0)
    (hfin : liminf (fun n ↦ ticks T n p) atTop < ∞) : peak (T+1) p ≤ peak T p := by
  by_contra! hg
  let D := peak (T+1) p - peak T p
  have hD : 0 < D := sub_pos.mpr hg
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hfin.ne
  let ε := D / ((k : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n, hn, hb⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hk).and_eventually
    (small_increments hp T hε)).exists
  have hle : ENNReal.ofReal D ≤ ENNReal.ofReal (ε * k) := by
    rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_natCast]
    exact hb.trans (mul_le_mul_right hn.le _)
  have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have heq : ε * ((k : ℝ) + 1) = D := div_mul_cancel₀ _ (by positivity)
  linarith

lemma brownian_no_density (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {T : ℝ≥0} (hT : 0 < T) {ξ : Ω → ℝ≥0} (mξ : Measurable ξ)
    (hξ : UniqueMaximumTime P W T ξ) : ¬ ContinuousDensity P T ξ := by
  intro hd
  obtain ⟨C, hC, hb⟩ := rise_bound hW hm hξ mξ hd
  apply new_record hW hm T
  filter_upwards [hW.cont, ticks_finite hT hC hm hb] with ω hc hf
  exact ((peak_spec hc (T+1)).1 _ le_rfl).trans (no_growth hc T hf)

/- 常系数方程的左端点和望远镜相消。 -/
omit [MeasurableSpace Ω] in
lemma unit_sum (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    leftSum W W (fun _ ↦ 0) (fun _ ↦ 1) t n ω =
      W ((n : ℝ≥0) * (t / n)) ω - W 0 ω := by
  simpa only [leftSum, zero_mul, zero_add, one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    using Finset.sum_range_sub (fun i : ℕ ↦ W (i * (t / n)) ω) n

lemma brownian_solves (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    Solves P W W (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨hm, hW.cont, hW.eval_zero_ae_eq_zero, ?_, ?_⟩
  · intro s
    have hg : Measurable (fun p : Iic s → ℝ ↦ fun i ↦ (p i, p i)) :=
      measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).prodMk (measurable_pi_apply i)
    exact (hW.indepFun_shift s).comp measurable_id hg
  · intro t
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      rw [funext (unit_sum W t n)]
      exact ((hm ((n : ℝ≥0) * (t / n))).sub (hm 0)).aestronglyMeasurable
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [unit_sum, mul_div_cancel₀ _ (by positivity), h0, sub_zero]

end
end OMA.S_mo_433664_c2

open OMA.S_mo_433664_c2

theorem OMA.solution : type_of% @OMA.S_mo_433664_c2.main := by
  intro Ω mΩ P hP W hW hm T hT
  have mξ : Measurable (fun ω ↦ firstPeak T (W · ω)) :=
    (firstPeak_meas T).comp (path_meas hm)
  have hξ := firstPeak_spec hW hm T
  exact ⟨fun _ ↦ 0, fun _ ↦ 1, W, fun ω ↦ firstPeak T (W · ω),
    ⟨0, LipschitzWith.const 0⟩, ⟨0, LipschitzWith.const 1⟩, ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩,
    brownian_solves hW hm, mξ, hξ, brownian_no_density hW hm hT mξ hξ⟩
