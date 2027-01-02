import OMAStatements.S_mo_283646_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open OMA.S_mo_283646_c2

namespace InterpolationProof

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {B X H : ℝ≥0 → Ω → ℝ}

/- 对过去事件 A，把指示函数并入左端系数，再对独立的 Brownian 增量取期望。 -/
omit [IsProbabilityMeasure P] in
private lemma step_mean (hb : IsBrownianReal B P) {u v : ℝ≥0}
    (hi : Indep (F u) (MeasurableSpace.comap (B v - B u) inferInstance) P)
    {Y : Ω → ℝ} (hm : StronglyMeasurable[F u] Y) (hy : Integrable Y P)
    {A : Set Ω} (ha : MeasurableSet[F u] A) :
    Integrable (Y * (B v - B u)) P ∧
      (∫ ω in A, (Y * (B v - B u)) ω ∂P) = 0 := by
  have hd := (hb.integrable_eval v).sub (hb.integrable_eval u)
  have h : IndepFun Y (B v - B u) P :=
    indep_of_indep_of_le_left hi hm.measurable.comap_le
  refine ⟨h.integrable_mul hy hd, ?_⟩
  have h' : IndepFun (A.indicator Y) (B v - B u) P :=
    indep_of_indep_of_le_left hi (hm.indicator ha).measurable.comap_le
  rw [← integral_indicator (F.le u _ ha)]
  have he : A.indicator (Y * (B v - B u)) = A.indicator Y * (B v - B u) :=
    funext fun _ => Set.indicator_mul_left _ _ _
  rw [he, h'.integral_mul_eq_mul_integral (hy.indicator (F.le u _ ha)).1 hd.1,
    integral_sub' (hb.integrable_eval v) (hb.integrable_eval u),
    hb.integral_eval, hb.integral_eval, sub_self, mul_zero]

private lemma sums (hb : IsBrownianReal B P)
    (hi : ∀ u v : ℝ≥0, u ≤ v →
      Indep (F u) (MeasurableSpace.comap (B v - B u) inferInstance) P)
    (hh : StronglyAdapted F H) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hl : ∀ u, MemLp (active H τ u) 2 P) (s t : ℝ≥0) (N : ℕ) :
    Integrable (leftSum B H τ s t N) P ∧ ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ ω in A, leftSum B H τ s t N ω ∂P) = 0 := by
  let g := grid s t N
  let Y := fun k : ℕ => active H τ (g k) * (B (g (k+1)) - B (g k))
  have aux (k : ℕ) (A : Set Ω) (ha : MeasurableSet[F s] A) :
      Integrable (Y k) P ∧ (∫ ω in A, Y k ω ∂P) = 0 := by
    have hu : s ≤ g k := le_self_add
    have hv : g k ≤ g (k+1) := by
      dsimp [g, grid]
      gcongr
      exact Nat.le_succ k
    exact step_mean hb (hi _ _ hv) ((hh _).indicator (hτ.measurableSet_gt _))
      ((hl _).integrable (by norm_num)) (F.mono hu _ ha)
  have int (k : ℕ) := (aux k Set.univ MeasurableSet.univ).1
  refine ⟨integrable_finsetSum' _ (fun k _ => int k), ?_⟩
  intro A ha
  change (∫ ω in A, (∑ k ∈ Finset.range N, Y k) ω ∂P) = 0
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun k _ => (int k).restrict)]
  exact Finset.sum_eq_zero fun k _ => (aux k A ha).2

/- 概率空间上的均方收敛蕴含 L¹ 收敛，因而可对每个过去事件传递积分等式。 -/
private lemma pass_limit {Z : Ω → ℝ} {S : ℕ → Ω → ℝ}
    (hz : AEStronglyMeasurable Z P) (hs : ∀ n, Integrable (S n) P)
    (hc : Tendsto (fun n => eLpNorm (S n - Z) 2 P) atTop (𝓝 0)) :
    Integrable Z P ∧ ∀ A : Set Ω, (∀ n, (∫ ω in A, S n ω ∂P) = 0) →
      (∫ ω in A, Z ω ∂P) = 0 := by
  have h1 : Tendsto (fun n => eLpNorm (S n - Z) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) (fun n => eLpNorm_le_eLpNorm_of_exponent_le
        (by norm_num) ((hs n).1.sub hz))
  constructor
  · obtain ⟨n, hn⟩ := (h1.eventually_lt_const ENNReal.zero_lt_top).exists
    have hdiff : MemLp (S n - Z) 1 P := ⟨(hs n).1.sub hz, hn⟩
    simpa using (hs n).sub (hdiff.integrable le_rfl)
  · intro A ha
    have h := tendsto_setIntegral_of_L1' Z hz (Eventually.of_forall hs) h1 A
    simp_rw [ha] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

lemma local_of_differential (hb : IsBrownianReal B P)
    (hi : ∀ u v : ℝ≥0, u ≤ v →
      Indep (F u) (MeasurableSpace.comap (B v - B u) inferInstance) P)
    (hx : StronglyAdapted F X) (hc : ∀ ω, Continuous fun s => X s ω)
    (h0 : Integrable (X 0) P) (hh : StronglyAdapted F H)
    (hd : HasBrownianDifferential F P B X H) :
    Locally (fun Y => Martingale Y F P) F X P := by
  obtain ⟨τ, ht, h⟩ := hd
  refine ⟨τ, ht, fun n => ?_⟩
  have hτ := ht.isStoppingTime n
  let Z := stoppedProcess X (τ n)
  have hm : StronglyAdapted F Z := hx.stoppedProcess hc hτ
  have inc (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (Z t - Z s) P ∧ ∀ A : Set Ω, MeasurableSet[F s] A →
        (∫ ω in A, (Z t - Z s) ω ∂P) = 0 := by
    have sums' := sums hb hi hh hτ (h n).1 s t
    have lim := pass_limit (((hm t).mono (F.le t)).sub
      ((hm s).mono (F.le s))).aestronglyMeasurable (fun N => (sums' N).1) ((h n).2 s t hst)
    exact ⟨lim.1, fun A ha => lim.2 A fun N => (sums' N).2 A ha⟩
  have hz0 : Z 0 = X 0 := funext fun ω =>
    stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le)
  have hint (s : ℝ≥0) : Integrable (Z s) P := by
    have hzero : Integrable (Z 0) P := hz0.symm ▸ h0
    simpa using (inc 0 s zero_le).1.add hzero
  let D := {ω | (⊥ : WithTop ℝ≥0) < τ n ω}
  have hD (s : ℝ≥0) : MeasurableSet[F s] D :=
    F.mono (show (0 : ℝ≥0) ≤ s from zero_le) _ (hτ.measurableSet_gt 0)
  have hd' : MeasurableSet D := F.le 0 _ (hD 0)
  simp_rw [stoppedProcess_indicator_comm']
  refine ⟨fun s => (hm s).indicator (hD s), fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) ((hint t).indicator hd')
    (fun _ _ _ => ((hint s).indicator hd').integrableOn) ?_
    ((hm s).indicator (hD s)).aestronglyMeasurable).symm
  intro A ha _
  rw [setIntegral_indicator hd', setIntegral_indicator hd']
  have eq := (inc s t hst).2 _ (ha.inter (hD s))
  rw [integral_sub' (hint t).restrict (hint s).restrict, sub_eq_zero] at eq
  exact eq.symm


variable {φ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {T : ℝ≥0} {x : ℝ}

private lemma weight_adapted (ha : StronglyAdapted F B)
    (hc : ∀ ω, Continuous fun s => B s ω) (hψ : Continuous ψ) (x : ℝ) :
    StronglyAdapted F (weight ψ x B) := by
  intro s
  -- 把积分变量截在 s，使整个参数族都对 F s 可测，且不改变区间内的积分。
  let f : ℝ → Ω → ℝ := fun r ω => ψ (x + B (min r.toNNReal s) ω)
  let : MeasurableSpace Ω := F s
  have hf : StronglyMeasurable (Function.uncurry f) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    · intro ω
      exact hψ.comp (continuous_const.add ((hc ω).comp
        (continuous_real_toNNReal.min continuous_const)))
    · intro r
      exact hψ.comp_stronglyMeasurable (stronglyMeasurable_const.add
        ((ha _).mono (F.mono (min_le_right r.toNNReal s))))
  have he : weight ψ x B s =
      fun ω => Real.exp (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), f r ω) := by
    funext ω
    unfold weight
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.2)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [f, min_eq_left hrs]
  rw [he]
  exact Real.continuous_exp.comp_stronglyMeasurable
    (hf.integral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (s : ℝ))))

omit m in
private lemma weight_continuous (hc : ∀ ω, Continuous fun s => B s ω)
    (hψ : Continuous ψ) (x : ℝ) (ω : Ω) : Continuous fun s => weight ψ x B s ω := by
  have hf : Continuous fun r : ℝ => ψ (x + B r.toNNReal ω) :=
    hψ.comp (continuous_const.add ((hc ω).comp continuous_real_toNNReal))
  exact Real.continuous_exp.comp
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hf.intervalIntegrable a b) 0).comp NNReal.continuous_coe)

lemma interpolation_local (hb : IsBrownianReal B P) (ha : StronglyAdapted F B)
    (hc : ∀ ω, Continuous fun s => B s ω)
    (hi : ∀ u v : ℝ≥0, u ≤ v →
      Indep (F u) (MeasurableSpace.comap (B v - B u) inferInstance) P)
    (hψ : Continuous ψ) (hφ : Continuous (Function.uncurry φ))
    (hdx : Continuous fun p : ℝ × ℝ => deriv (φ p.1) p.2)
    (hd : HasBrownianDifferential F P B (interpolation φ ψ T x B) (diffusion φ ψ T x B)) :
    Locally (fun Y => Martingale Y F P) F (interpolation φ ψ T x B) P := by
  have hw := weight_adapted ha hc hψ x
  apply local_of_differential hb hi _ _ _ _ hd
  · intro s
    have hst := min_le_left s T
    apply StronglyMeasurable.mono _ (F.mono hst)
    exact (hφ.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
      (stronglyMeasurable_const.add (ha (min s T))))).mul (hw _)
  · intro ω
    have hf : Continuous fun u : ℝ≥0 =>
        φ ((T : ℝ) - u) (x + B u ω) * weight ψ x B u ω :=
      (hφ.comp ((continuous_const.sub NNReal.continuous_coe).prodMk
        (continuous_const.add (hc ω)))).mul (weight_continuous hc hψ x ω)
    exact hf.comp (continuous_id.min continuous_const)
  · refine (integrable_const (μ := P) (φ T x)).congr ?_
    filter_upwards [hb.eval_zero_ae_eq_zero] with ω hω
    simp [interpolation, weight, hω]
  · intro s
    unfold diffusion
    by_cases h : s < T
    · simp only [if_pos h]
      exact (hw s).mul (hdx.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
        (stronglyMeasurable_const.add (ha s))))
    · simp only [if_neg h]
      exact stronglyMeasurable_const

lemma sign (ht : ∀ y, Differentiable ℝ (fun u => φ u y)) :
    solvesPDE φ ψ T ↔
    ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y, generator φ ψ T s y = 0 := by
  have eq (s y : ℝ) :
      generator φ ψ T s y = 0 ↔
        deriv (fun v => φ v y) ((T : ℝ) - s) =
        deriv (deriv (φ ((T : ℝ) - s))) y / 2 + ψ y * φ ((T : ℝ) - s) y := by
    have h : HasDerivAt (fun r : ℝ => (T : ℝ) - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (T : ℝ)
    have e := ((ht y ((T : ℝ) - s)).hasDerivAt.comp s h).deriv
    unfold generator
    rw [show deriv (fun r : ℝ => φ ((T : ℝ) - r) y) s = _ from e]
    constructor <;> intro hj <;> linarith
  have rev (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      (T : ℝ) - u ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  constructor
  · intro hp s hs y
    exact (eq s y).2 (hp _ (rev _ hs) y)
  · intro hg u hu y
    simpa only [sub_sub_cancel] using (eq _ y).1 (hg _ (rev _ hu) y)

omit m in
lemma drift_zero (hg : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y, generator φ ψ T s y = 0) :
    driftIntegral φ ψ T x B = 0 := by
  funext s ω
  unfold driftIntegral
  have hh : Set.EqOn (fun r : ℝ =>
      weight ψ x B r.toNNReal ω * generator φ ψ T r (x + B r.toNNReal ω))
      (fun _ => (0 : ℝ)) (Set.uIcc 0 (↑(min s T) : ℝ)) := by
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (↑(min s T) : ℝ) from (min s T).2)]
    intro r hr
    dsimp only
    rw [hg r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (min_le_right s T))⟩, mul_zero]
  rw [intervalIntegral.integral_congr hh]
  simp

end InterpolationProof

open InterpolationProof

theorem OMA.solution : type_of% @OMA.S_mo_283646_c2.main := by
  intro Ω m P hp F B hb ha hc hi φ ψ T x hψ hφ ht _ _ hdx
  dsimp only
  have direct := interpolation_local (T := T) (x := x) hb ha hc hi hψ hφ hdx
  have sg := sign (ψ := ψ) (T := T) ht
  refine ⟨direct, sg, fun pde => ?_⟩
  rw [drift_zero (x := x) (B := B) (sg.mp pde), sub_zero]
  exact direct
