import OMAStatements.S_mo_313839_c2

open MeasureTheory Filter Set OMA.S_mo_313839_c2
open scoped Topology NNReal ENNReal

namespace Floquet

variable {n : ℕ} {A : ℝ → State n →L[ℝ] State n} {T C a : ℝ}
  {w x y : ℝ → State n}

private def Hom (A : ℝ → State n →L[ℝ] State n) (z : ℝ → State n) : Prop :=
  ContinuousOn z (Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt z (A t (z t)) t

private def Stable (A : ℝ → State n →L[ℝ] State n) (C a : ℝ) : Prop :=
  ∀ z : ℝ → State n, ContinuousOn z (Ici 0) →
    (∀ t : ℝ, 0 < t → HasDerivAt z (A t (z t)) t) →
    ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ C * Real.exp (-a * t) * ‖z 0‖

private theorem difference (hx : Solves A w x) (hy : Solves A w y) :
    Hom A (fun t => x t - y t) := by
  have e : (fun t => x t - y t) = fun t => (x t - w t) - (y t - w t) := by
    funext t
    abel
  refine ⟨e.symm ▸ hx.1.sub hy.1, ?_⟩
  intro t ht
  rw [map_sub, e]
  exact (hx.2 t ht).sub (hy.2 t ht)

private theorem estimate (h : Stable A C a) (hx : Solves A w x) (hy : Solves A w y)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖x t - y t‖ ≤ C * Real.exp (-a * t) * ‖x 0 - y 0‖ :=
  h _ (difference hx hy).1 (difference hx hy).2 t ht

private theorem shift (hT : 0 < T) (hA : Function.Periodic A T)
    (hx : Solves A w x) {v : ℝ → State n}
    (hw : ∀ t, 0 ≤ t → w (t + T) - w T = v t) :
    Solves A v (fun t => x (t + T)) := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      x (t + T) - v t = x (t + T) - w (t + T) + w T := by
    rw [← hw t ht]
    abel
  constructor
  · have hc := hx.1.comp (continuous_id.add (continuous_const (y := T))).continuousOn
      (s := Ici (0 : ℝ)) (fun t ht => add_nonneg (mem_Ici.mp ht) hT.le)
    exact (hc.add continuousOn_const).congr (fun t ht => he t ht)
  · intro t ht
    have hd := (hx.2 (t + T) (add_pos ht hT)).comp_add_const t T
    rw [hA t] at hd
    apply (hd.add_const (w T)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs using he s (le_of_lt hs)

/- 齐次解的初值形成有限维闭子空间。因此只需在时刻零证明收敛，
   无须交换求导和随机极限。 -/
private def initials (A : ℝ → State n →L[ℝ] State n) : Submodule ℝ (State n) where
  carrier := {b | ∃ z, Hom A z ∧ z 0 = b}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨continuousOn_const, ?_⟩, rfl⟩
    intro t _
    rw [map_zero]
    exact hasDerivAt_const t _
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨fun t => z t + v t, ⟨hz.1.add hv.1, ?_⟩, rfl⟩
    intro t ht
    rw [map_add]
    exact (hz.2 t ht).add (hv.2 t ht)
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    refine ⟨fun t => c • z t, ⟨hz.1.const_smul c, ?_⟩, rfl⟩
    intro t ht
    rw [map_smul]
    exact (hz.2 t ht).const_smul c

private theorem limit_solution (h : Stable A C a) (f : ℕ → ℝ → State n)
    (hf : ∀ k, Solves A w (f k)) (hc : CauchySeq (fun k => f k 0)) :
    let y := fun t => limUnder atTop (fun k => f k t)
    Solves A w y ∧ ∀ t, 0 ≤ t → Tendsto (fun k => f k t) atTop (𝓝 (y t)) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  have hm : b - f 0 0 ∈ initials A :=
    (initials A).closed_of_finiteDimensional.mem_of_tendsto
      (hb.sub (tendsto_const_nhds (x := f 0 0)))
      (Eventually.of_forall fun k => ⟨_, difference (hf k) (hf 0), rfl⟩)
  obtain ⟨z, hz, he⟩ := hm
  let g := fun t => f 0 t + z t
  have hg : Solves A w g := by
    have eq : (fun t => g t - w t) = fun t => (f 0 t - w t) + z t := by
      funext t
      dsimp [g]
      abel
    refine ⟨?_, ?_⟩
    · rw [eq]
      exact (hf 0).1.add hz.1
    · intro t ht
      rw [eq, show g t = f 0 t + z t from rfl, map_add]
      exact ((hf 0).2 t ht).add (hz.2 t ht)
  have hg0 : g 0 = b := by simp [g, he]
  have htend (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun k => f k t) atTop (𝓝 (g t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => estimate h (hf k) hg t ht)
    rw [hg0]
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hb).const_mul (C * Real.exp (-a * t))
  have eq (t : ℝ) (ht : 0 ≤ t) := (htend t ht).limUnder_eq
  refine ⟨⟨hg.1.congr (fun t ht => congrArg (· - w t) (eq t ht)), ?_⟩, ?_⟩
  · intro t ht
    dsimp only
    rw [eq t ht.le]
    apply (hg.2 t ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs using congrArg (· - w s) (eq s (le_of_lt hs))
  · intro t ht
    dsimp only
    rw [eq t ht]
    exact htend t ht

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {σ : Ω → Ω}

private theorem summable_shift (hs : MeasurePreserving σ P P)
    {D : Ω → State n} (hd : Integrable D P) (hT : 0 < T) (ha : 0 < a) (hC : 0 < C) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ => C * Real.exp (-a * (k * T)) * ‖D (σ^[k] ω)‖) := by
  let r := fun k : ℕ => C * Real.exp (-a * (k * T))
  have hr : Summable r := by
    have hu : Real.exp (-a * T) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hT)
    apply ((summable_geometric_of_lt_one (Real.exp_pos _).le hu).mul_left C).congr
    intro k
    dsimp [r]
    rw [← Real.exp_nat_mul]
    ring_nf
  let F := fun k : ℕ => r k • (D ∘ σ^[k])
  have hm (k : ℕ) : AEStronglyMeasurable (F k) P :=
    ((hs.iterate k).integrable_comp hd.1 |>.mpr hd).1.const_smul _
  have hsum : (∑' k, eLpNorm (F k) 1 P) ≠ ∞ := by
    simp only [F, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hd.1 (hs.iterate _),
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_enorm_ne_top_iff_summable_norm.mpr hr.norm)
      (memLp_one_iff_integrable.mpr hd).2.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (le_refl 1) hm hsum] with ω hω
  have hr0 (k : ℕ) : 0 ≤ r k := mul_nonneg hC.le (Real.exp_pos _).le
  simpa only [F, Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hr0 _)] using hω

private theorem block_bound (hA : Continuous A) {z : ℝ → State n}
    (hz : Hom A z) {B K : ℝ} (hK : ∀ t ∈ Icc 0 B, ‖A t‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 B) : ‖z t‖ ≤ ‖z 0‖ * Real.exp (K * t) := by
  have hd : ∀ s ∈ Ico 0 B, HasDerivWithinAt z (A s (z s)) (Ici s) s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h
    · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
        (fun x hx => (hz.2 x hx).differentiableAt.differentiableWithinAt)
        ((hz.1 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin
      have hc := (hA.continuousOn.clm_apply hz.1) 0 self_mem_Ici
      apply (hc.mono Ioi_subset_Ici_self).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx using (hz.2 x hx).deriv.symm
    · exact (hz.2 s h).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Ico 0 B) : ‖A s (z s)‖ ≤ K * ‖z s‖ + 0 := by
    rw [add_zero]
    exact ((A s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩) (norm_nonneg _))
  simpa only [gronwallBound_ε0, sub_zero] using
    norm_le_gronwallBound_of_norm_deriv_right_le (hz.1.mono Icc_subset_Ici_self)
      hd (le_refl _) hb t ht

private theorem exponential (hT : 0 < T) (ha : 0 < a) (hc : Continuous A)
    (hp : Function.Periodic A T) (hs : FloquetStable A T a) :
    ∃ C : ℝ, 0 < C ∧ Stable A C a := by
  obtain ⟨p, hpos, hcontract⟩ := hs
  let B := (p : ℝ) * T
  have hB : 0 < B := mul_pos (by exact_mod_cast hpos) hT
  have hper : Function.Periodic A B := by simpa [B, nsmul_eq_mul] using hp.nsmul p
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn A (Icc 0 B))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hB.le⟩)
  let C := Real.exp ((K + a) * B)
  have aux (j : ℕ) (z : ℝ → State n) (hz : Hom A z) (t : ℝ)
      (ht : 0 ≤ t) (hj : t ≤ j * B) : ‖z t‖ ≤ C * Real.exp (-a * t) * ‖z 0‖ := by
    induction j generalizing z t with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hj
      obtain rfl := le_antisymm hj ht
      have hC : 1 ≤ C := Real.one_le_exp_iff.mpr (by positivity)
      simpa using (le_mul_of_one_le_left (norm_nonneg (z 0)) hC)
    | succ j ih =>
      by_cases htB : t ≤ B
      · apply (block_bound hc hz hK ⟨ht, htB⟩).trans
        rw [mul_comm ‖z 0‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold C
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left htB (add_nonneg hK0 ha.le)]
      · have hz' : Hom A (fun s => z (s + B)) := by
          constructor
          · exact hz.1.comp (continuous_id.add (continuous_const (y := B))).continuousOn
              (fun s h => add_nonneg (mem_Ici.mp h) hB.le)
          · intro s hs
            rw [← hper s]
            exact (hz.2 (s + B) (add_pos hs hB)).comp_add_const s B
        rw [Nat.cast_succ, add_mul, one_mul] at hj
        have h := ih _ hz' (t - B) (by linarith) (by linarith)
        simp only [sub_add_cancel, zero_add] at h
        have hb : ‖z B‖ ≤ Real.exp (-a * B) * ‖z 0‖ := hcontract z hz.1 hz.2
        apply h.trans
        calc
          _ ≤ C * Real.exp (-a * (t - B)) * (Real.exp (-a * B) * ‖z 0‖) :=
            mul_le_mul_of_nonneg_left hb (by unfold C; positivity)
          _ = _ := by
            rw [← mul_assoc, mul_assoc C, ← Real.exp_add, show -a * (t - B) + -a * B = -a * t by ring]
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro z h1 h2 t ht
  obtain ⟨j, hj⟩ := exists_nat_gt (t / B)
  exact aux j z ⟨h1, h2⟩ t ht ((div_lt_iff₀ hB).mp hj).le

variable {ℱ : Filtration ℝ m} {W X : ℝ → Ω → State n}

private theorem paths (hw : Brownian P ℱ W) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) (Ici 0) := by
  have h : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t : ℝ≥0 => W t ω i) :=
    ae_all_iff.mpr (fun i => (hw.1 i).cont)
  filter_upwards [h] with ω hω
  have hc : Continuous (fun t : ℝ≥0 => W t ω) := continuous_pi hω
  apply (hc.comp continuous_real_toNNReal).continuousOn.congr
  intro t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t (mem_Ici.mp ht)]

/- Brownian 运动的二阶矩给出有限时段上的一阶可积性。
   对零测集上的路径作临时修改，仅用于乘积可测性。 -/
private theorem noise_integral [IsProbabilityMeasure P] (hw : Brownian P ℱ W) (hT : 0 < T) :
    Integrable (fun ω => ∫ t in (0 : ℝ)..T, ‖W t ω‖) P := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hm : AEStronglyMeasurable (Function.uncurry W) (μ.prod P) := by
    obtain ⟨N, hn, hmN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (paths hw))
    let V := fun t => Nᶜ.indicator (W (max t 0))
    have hV : Measurable (Function.uncurry V) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro ω
        by_cases hω : ω ∈ N
        · simp [V, hω, continuous_const]
        · have hc : ContinuousOn (fun t => W t ω) (Ici 0) := by
            by_contra h
            exact hω (hn h)
          simp only [V, Set.indicator_of_mem (mem_compl hω)]
          exact hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
      · intro t
        exact ((hw.2.2.1 _ (le_max_right t 0)).mono (ℱ.le _) le_rfl).indicator hmN.compl
    apply hV.aestronglyMeasurable.congr
    have ht : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
    have he : ∀ᵐ ω ∂P, ω ∉ N := by simpa [ae_iff] using hz
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae he] with p hp hω
    simp only [Function.uncurry, V, indicator_of_mem (mem_compl hω), max_eq_left hp.1.le]
  have hi : Integrable (Function.uncurry W) (μ.prod P) := by
    apply integrable_pi_iff.mpr
    intro i
    let f := fun p : ℝ × Ω => W p.1 p.2 i
    have hfm : AEStronglyMeasurable f (μ.prod P) :=
      (continuous_apply i).comp_aestronglyMeasurable hm
    have hf : MemLp f 2 (μ.prod P) := by
      apply (memLp_two_iff_integrable_sq hfm).mpr
      apply (integrable_prod_iff (hfm.pow 2)).mpr
      have hb := (hw.1 i).toIsPreBrownianReal
      constructor
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T)
          measurableSet_Ioc] with t ht
        have h := (hb.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two
        simpa only [f, Pi.pow_apply, Real.coe_toNNReal t ht.1.le] using
          (memLp_two_iff_integrable_sq h.1).mp h
      · have hj : Integrable (fun t : ℝ => t) μ :=
          (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := T)).mono_set Ioc_subset_Icc_self
        apply hj.congr
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T)
          measurableSet_Ioc] with t ht
        have h := hb.covariance_eval t.toNNReal t.toNNReal
        simp only [ProbabilityTheory.covariance, hb.integral_eval, sub_zero, min_self] at h
        simpa only [f, Pi.pow_apply, Real.norm_eq_abs, abs_pow, sq_abs, ← pow_two,
          Real.coe_toNNReal t ht.1.le] using h.symm
    exact hf.integrable (by norm_num)
  simp_rw [intervalIntegral.integral_of_le hT.le]
  exact hi.integral_norm_prod_right

private theorem forced_bound (hA : Continuous A) (hw : ContinuousOn w (Ici 0))
    (hx : Solves A w x) (hT : 0 < T) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K) :
    ‖x T‖ ≤ (‖x 0 - w 0‖ + K * (∫ t in (0 : ℝ)..T, ‖w t‖)) *
      Real.exp (K * T) + ‖w T‖ := by
  let z := fun t => x t - w t
  let F := fun t => K * ‖z (max t 0)‖
  have hF : Continuous F := continuous_const.mul (hx.1.comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0)).norm
  let b := ‖z 0‖ + K * (∫ t in (0 : ℝ)..T, ‖w t‖)
  let g := fun t => b + ∫ s in (0 : ℝ)..t, F s
  have hdiff (t : ℝ) : HasDerivAt g (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add b
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : ‖z t‖ ≤ g t := by
    have hc : ContinuousOn x (Ici 0) :=
      (hx.1.add hw).congr (fun _ _ => (sub_add_cancel _ _).symm)
    have hi := ((hA.continuousOn.clm_apply hc).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have he : (∫ s in (0 : ℝ)..t, A s (x s)) = z t - z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hx.1.mono Icc_subset_Ici_self) (fun s hs => hx.2 s hs.1) hi
    have hwi (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable (fun s => ‖w s‖) volume 0 r :=
      (hw.norm.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr
    have hwi' := (hwi t ht.1).const_mul K
    have hh := intervalIntegral.integral_mono_on ht.1 hi.norm
      ((hF.intervalIntegrable 0 t).add hwi') (by
        intro s hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have he' : ‖x s‖ ≤ ‖z s‖ + ‖w s‖ := norm_le_norm_sub_add _ _
        simp only [F, max_eq_left hs.1]
        rw [← mul_add]
        exact ((A s).le_opNorm _).trans (mul_le_mul (hK s hs') he' (norm_nonneg _) hK0))
    rw [intervalIntegral.integral_add (hF.intervalIntegrable 0 t) hwi',
      intervalIntegral.integral_const_mul K (fun s => ‖w s‖)] at hh
    have hsub := (intervalIntegral.norm_integral_le_integral_norm ht.1).trans hh
    rw [he] at hsub
    have hm := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1
      ht.2 (Eventually.of_forall (fun _ => norm_nonneg _)) (hwi T hT.le)) hK0
    unfold g b
    linarith [norm_le_norm_sub_add (z t) (z 0)]
  have hder (t : ℝ) (ht : t ∈ Ico 0 T) : ‖F t‖ ≤ K * ‖g t‖ + 0 := by
    simp only [F, max_eq_left ht.1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0,
      abs_of_nonneg (norm_nonneg _), add_zero]
    exact mul_le_mul_of_nonneg_left ((hle t ⟨ht.1, ht.2.le⟩).trans (le_abs_self _)) hK0
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (mul_nonneg hK0
    (intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _)))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (continuous_iff_continuousAt.mpr (fun t => (hdiff t).continuousAt)).continuousOn
    (fun s _ => (hdiff s).hasDerivWithinAt)
    (show ‖g 0‖ ≤ b by simp [g, abs_of_nonneg hb]) hder T ⟨hT.le, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hg
  exact (norm_le_norm_sub_add (x T) (w T)).trans (add_le_add_left
    ((hle T ⟨hT.le, le_rfl⟩).trans ((le_abs_self _).trans hg)) _)

private theorem endpoint [IsProbabilityMeasure P] (hw : Brownian P ℱ W) (hT : 0 < T)
    (hc : Continuous A) (hm : Measurable[ℱ T] (X T)) (h0 : Integrable (X 0) P)
    (hx : ∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => X t ω)) : Integrable (X T) P := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn A (Icc 0 T))
  have hK0 := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  have hw' (t : ℝ) (ht : 0 ≤ t) : Integrable (W t) P := by
    apply integrable_pi_iff.mpr
    intro i
    simpa only [Real.coe_toNNReal t ht] using (hw.1 i).toIsPreBrownianReal.integrable_eval t.toNNReal
  have hi := (((h0.sub (hw' 0 le_rfl)).norm.add
    ((noise_integral hw hT).const_mul K)).mul_const (Real.exp (K * T))).add (hw' T hT.le).norm
  apply hi.mono' (hm.mono (ℱ.le T) le_rfl).aestronglyMeasurable
  filter_upwards [paths hw, hx] with ω hω hxω using forced_bound hc hω hxω hT hK0 hK

private noncomputable def pull (T : ℝ) (σ : Ω → Ω) (X : ℝ → Ω → State n)
    (k : ℕ) (t : ℝ) (ω : Ω) : State n := X (t + k * T) (σ^[k] ω)

omit m in
private theorem pull_step (k : ℕ) (t : ℝ) (ω : Ω) :
    pull T σ X (k + 1) t ω = pull T σ X k (t + T) (σ ω) := by
  simp only [pull, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one]
  rw [show t + (↑k + 1) * T = t + T + ↑k * T by ring]

private theorem pull_solves (hT : 0 < T) (hA : Function.Periodic A T)
    (hs : MeasurePreserving σ P P)
    (hw : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → W (t + T) (σ ω) - W T (σ ω) = W t ω)
    (hx : ∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => X t ω)) (k : ℕ) :
    ∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => pull T σ X k t ω) := by
  induction k with
  | zero => simpa [pull] using hx
  | succ k ih =>
    filter_upwards [hw, hs.quasiMeasurePreserving.ae ih] with ω hwω hxω
    simp only [pull_step]
    exact shift hT hA hxω hwω

private theorem pull_cauchy (hT : 0 < T) (ha : 0 < a) (hC : 0 < C)
    (hA : Function.Periodic A T) (h : Stable A C a)
    (hs : MeasurePreserving σ P P)
    (hw : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → W (t + T) (σ ω) - W T (σ ω) = W t ω)
    (h0 : Integrable (X 0) P) (h1 : Integrable (X T) P)
    (hx : ∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => X t ω)) :
    ∀ᵐ ω ∂P, CauchySeq (fun k => pull T σ X k 0 ω) := by
  let D := fun ω => X T (σ ω) - X 0 ω
  have hd : Integrable D P := ((hs.integrable_comp h1.1).mpr h1).sub h0
  have hp : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      ‖X (t + T) (σ ω) - X t ω‖ ≤ C * Real.exp (-a * t) * ‖D ω‖ := by
    filter_upwards [hw, hx, hs.quasiMeasurePreserving.ae hx] with ω hW hX hS
    intro t ht
    simpa only [zero_add, D] using estimate h (shift hT hA hS hW) hX t ht
  have hp' := ae_all_iff.mpr (fun k : ℕ => (hs.iterate k).quasiMeasurePreserving.ae hp)
  filter_upwards [hp', summable_shift hs hd hT ha hC] with ω hω hsum
  apply cauchySeq_of_summable_dist
  apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ hsum
  intro k
  rw [dist_comm, dist_eq_norm]
  simp only [pull, zero_add, Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
  exact hω k (k * T) (by positivity)

private theorem pull_adapted (hT : 0 < T)
    (hs : ∀ t, 0 ≤ t → Measurable[ℱ t, ℱ (t + T)] σ)
    (hx : ∀ t, 0 ≤ t → Measurable[ℱ t] (X t)) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Measurable[ℱ t] (pull T σ X k t) := by
  induction k generalizing t with
  | zero =>
    rw [show pull T σ X 0 t = X t by funext ω; simp [pull]]
    exact hx t ht
  | succ k ih =>
    have eq : pull T σ X (k + 1) t = pull T σ X k (t + T) ∘ σ := funext (pull_step k t)
    rw [eq]
    exact (ih _ (add_nonneg ht hT.le)).comp (hs t ht)

private theorem measurable_limit {f : ℕ → Ω → State n} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun ω => limUnder atTop (fun k => f k ω)) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun k => (hf k).stronglyMeasurable)).measurable

private theorem laws [IsProbabilityMeasure P] (hT : 0 < T)
    (hs : MeasurePreserving σ P P) (hx : ∀ t, 0 ≤ t → Measurable[ℱ t] (X t))
    {Y : ℝ → Ω → State n}
    (hl : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → Tendsto (fun k => pull T σ X k t ω) atTop (𝓝 (Y t ω)))
    (d : ℕ) (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i)
    (φ : (Fin d → State n) → ℝ) (hc : Continuous φ) (hb : ∃ B, ∀ v, ‖φ v‖ ≤ B) :
    Tendsto (fun k : ℕ => ∫ ω, φ (fun i => X (u i + k * T) ω) ∂P)
      atTop (𝓝 (∫ ω, φ (fun i => Y (u i) ω) ∂P)) := by
  obtain ⟨B, hB⟩ := hb
  let f := fun (k : ℕ) ω => φ (fun i => X (u i + k * T) ω)
  have hm (k : ℕ) : Measurable (f k) := by
    apply hc.measurable.comp
    exact measurable_pi_lambda _ (fun i =>
      (hx _ (add_nonneg (hu i) (by positivity))).mono (ℱ.le _) le_rfl)
  have he (k : ℕ) : (∫ ω, f k (σ^[k] ω) ∂P) = ∫ ω, f k ω ∂P := by
    rw [← integral_map (hs.iterate k).measurable.aemeasurable
      (hm k).aestronglyMeasurable, (hs.iterate k).map_eq]
  change Tendsto (fun k => ∫ ω, f k ω ∂P) _ _
  simp_rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · exact fun k => ((hm k).comp (hs.iterate k).measurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => hB _
  · filter_upwards [hl] with ω hω
    exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr (fun i => hω (u i) (hu i)))

end Floquet

open Floquet

theorem OMA.solution : type_of% @OMA.S_mo_313839_c2.main := by
  intro n Ω m P hP ℱ W X A T a σ hT ha hc hp hf hw hs hσ hshift hX h0 hx
  have h1 := endpoint hw hT hc (hX T hT.le) h0 hx
  obtain ⟨C, hC, h⟩ := exponential hT ha hc hp hf
  let Y := fun t ω => limUnder atTop (fun k => pull T σ X k t ω)
  have hy (t : ℝ) (ht : 0 ≤ t) : Measurable[ℱ t] (Y t) := by
    exact measurable_limit (m := ℱ t) (f := fun k => pull T σ X k t)
      (fun k => pull_adapted hT hσ hX k t ht)
  have hh : ∀ᵐ ω ∂P, Solves A (fun t => W t ω) (fun t => Y t ω) ∧
      ∀ t, 0 ≤ t → Tendsto (fun k => pull T σ X k t ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [ae_all_iff.mpr (pull_solves hT hp hs hshift hx),
      pull_cauchy hT ha hC hp h hs hshift h0 h1 hx] with ω hsol hlim
    exact limit_solution h (fun k t => pull T σ X k t ω) hsol hlim
  have hl := hh.mono (fun _ hω => hω.2)
  have hperiod : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → Y (t + T) (σ ω) = Y t ω := by
    filter_upwards [hl, hs.quasiMeasurePreserving.ae hl] with ω hω hσω
    intro t ht
    have hlim := (tendsto_add_atTop_iff_nat 1).mpr (hω t ht)
    simp only [pull_step] at hlim
    exact tendsto_nhds_unique (hσω _ (add_nonneg ht hT.le)) hlim
  refine ⟨Y, hy, ?_, hperiod, ?_, laws hT hs hX hl, C, hC, ?_⟩
  · filter_upwards [hh, paths hw] with ω hω hpath
    refine ⟨?_, hω.1⟩
    exact (hω.1.1.add hpath).congr (fun t _ => (sub_add_cancel _ _).symm)
  · intro d u hu
    let g := fun ω i => Y (u i + T) ω
    have hg : Measurable g := measurable_pi_lambda _ (fun i =>
      (hy _ (add_nonneg (hu i) hT.le)).mono (ℱ.le _) le_rfl)
    calc
      P.map g = (P.map σ).map g := by rw [hs.map_eq]
      _ = P.map (g ∘ σ) := Measure.map_map hg hs.measurable
      _ = _ := Measure.map_congr (hperiod.mono (fun ω hω => funext fun i => hω _ (hu i)))
  · filter_upwards [hx, hh] with ω hxω hyω using estimate h hxω hyω.1

