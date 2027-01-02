import OMAStatements.S_mo_251368_c2

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_251368_c2
noncomputable section

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev Law := ProbabilityMeasure I

private def mellin (μ : Law) (q : ℝ≥0) : ℝ :=
  ∫ x : I, (x : ℝ) ^ (q : ℝ) ∂μ

-- [0,1] 上所有概率测度的 Mellin 变换构成紧集，对逐点极限封闭。
private def M := Set.range mellin

private lemma closedM : IsClosed M := by
  have hc : Continuous mellin := by
    refine continuous_pi fun q => ?_
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : I => (x : ℝ) ^ (q : ℝ),
        (Real.continuous_rpow_const q.2).comp continuous_subtype_val⟩ : C(I, ℝ))
  exact isCompact_range hc |>.isClosed

private lemma unitM : (fun _ => (1 : ℝ)) ∈ M := by
  refine ⟨⟨Measure.dirac 1, inferInstance⟩, ?_⟩
  funext q
  simp [mellin]

private lemma mulM {f g : ℝ≥0 → ℝ} (hf : f ∈ M) (hg : g ∈ M) :
    (fun q => f q * g q) ∈ M := by
  obtain ⟨μ, rfl⟩ := hf
  obtain ⟨ν, rfl⟩ := hg
  let p := (μ : Measure I).prod (ν : Measure I)
  let b : I × I → I := fun x => x.1 * x.2
  have hb : Continuous b := continuous_fst.mul continuous_snd
  refine ⟨⟨p.map b, Measure.isProbabilityMeasure_map hb.measurable.aemeasurable⟩, ?_⟩
  funext q
  unfold mellin
  rw [ProbabilityMeasure.coe_mk, integral_map (f := fun x : I => (x : ℝ) ^ (q : ℝ)) hb.measurable.aemeasurable
    ((Real.continuous_rpow_const q.2).comp continuous_subtype_val).aestronglyMeasurable,
    ← integral_prod_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => Real.mul_rpow x.1.2.1 x.2.2.1

private lemma powM {f : ℝ≥0 → ℝ} (hf : f ∈ M) (m : ℕ) :
    (fun q => f q ^ m) ∈ M := by
  induction m with
  | zero => simpa using unitM
  | succ m ih => simp only [pow_succ]; exact mulM ih hf

private lemma powerCont (q : ℝ≥0) : Continuous (fun x : I => (x : ℝ) ^ (q : ℝ)) :=
  (Real.continuous_rpow_const q.2).comp continuous_subtype_val

private lemma mixM {f : ℝ≥0 → ℝ} (hf : f ∈ M) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (fun q => 1 - r + r * f q) ∈ M := by
  obtain ⟨μ, rfl⟩ := hf
  let ν := ENNReal.ofReal (1 - r) • Measure.dirac (1 : I) +
    ENNReal.ofReal r • (μ : Measure I)
  have h : 0 ≤ 1 - r := sub_nonneg.mpr hr'
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add h hr]
  refine ⟨⟨ν, hν⟩, ?_⟩
  funext q
  have hi : ∀ (ρ : Measure I) [IsFiniteMeasure ρ],
      Integrable (fun x : I => (x : ℝ) ^ (q : ℝ)) ρ :=
    fun _ _ => (powerCont q).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold mellin
  rw [ProbabilityMeasure.coe_mk]
  dsimp only [ν]
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal h]
  simp

-- 若 U 在 [0,1] 上均匀分布，则 U^(1/a) 服从 Beta(a,1) 分布。
private lemma betaM (a : ℝ) (ha : 0 < a) :
    (fun q : ℝ≥0 => a / (a + q)) ∈ M := by
  let b : I → I := fun x => ⟨(x : ℝ) ^ a⁻¹, Real.rpow_nonneg x.2.1 _,
    Real.rpow_le_one x.2.1 x.2.2 (by positivity)⟩
  have hb : Continuous b :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr ha.le)).comp
      continuous_subtype_val).subtype_mk _
  refine ⟨⟨(volume : Measure I).map b,
    Measure.isProbabilityMeasure_map hb.measurable.aemeasurable⟩, ?_⟩
  funext q
  unfold mellin
  rw [ProbabilityMeasure.coe_mk, integral_map hb.measurable.aemeasurable
    (powerCont q).aestronglyMeasurable]
  have hq : 0 ≤ a⁻¹ * (q : ℝ) := by positivity
  calc
    _ = ∫ x : I, (x : ℝ) ^ (a⁻¹ * (q : ℝ)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (Real.rpow_mul x.2.1 _ _).symm
    _ = _ := by
      rw [integral_subtype measurableSet_Icc (fun x : ℝ => x ^ (a⁻¹ * (q : ℝ))),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith : a⁻¹ * (q : ℝ) + 1 ≠ 0)]
      field_simp
      ring

-- 用二项近似构造单个跳跃项的指数变换，再利用 M 的闭性取极限。
private lemma jumpM (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    (fun q => Real.exp (-t * psiTerm q k)) ∈ M := by
  let a : ℝ := k + 1
  have ha : 0 < a := by unfold a; positivity
  apply closedM.mem_of_tendsto (b := atTop) (f := fun m : ℕ => fun q =>
    (1 + -t * psiTerm q k / m) ^ m)
  · exact tendsto_pi_nhds.mpr fun q => Real.tendsto_one_add_div_pow_exp _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t / a))]
    with m hm
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  apply powM
  have he : (fun q => 1 + -t * psiTerm q k / (m : ℝ)) =
      (fun q : ℝ≥0 => 1 - t / a / m + t / a / m * (a / (a + q))) := by
    funext q
    change 1 + -t * (a⁻¹ - (a + (q : ℝ))⁻¹) / m = _
    field_simp
    ring
  rw [he]
  exact mixM (betaM a ha) (by positivity) (div_le_one_of_le₀ hm.le hm'.le)

private lemma psiNonneg (q : ℝ≥0) (k : ℕ) : 0 ≤ psiTerm q k := by
  unfold psiTerm
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (le_add_of_nonneg_right q.2))

private lemma psiSummable (q : ℝ≥0) : Summable (psiTerm q) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (psiNonneg q) ?_ (hs.mul_left (q : ℝ))
  intro k
  simp only [psiTerm, Nat.cast_add, Nat.cast_one]
  have h : 0 < (k : ℝ) + 1 := by positivity
  field_simp
  nlinarith [sq_nonneg (q : ℝ)]

private lemma existsLaw (t : ℝ) (ht : 0 ≤ t) : ∃ μ, TaggedLaw t μ := by
  have h : (fun q => Real.exp (-t * ∑' k, psiTerm q k)) ∈ M := by
    apply closedM.mem_of_tendsto (b := atTop) (f := fun m : ℕ => fun q =>
      Real.exp (-t * ∑ k ∈ Finset.range m, psiTerm q k))
    · exact tendsto_pi_nhds.mpr fun q =>
        (((psiSummable q).hasSum.tendsto_sum_nat).const_mul (-t)).rexp
    apply Eventually.of_forall
    intro m
    induction m with
    | zero => simpa using unitM
    | succ m ih =>
      simp only [Finset.sum_range_succ, mul_add, Real.exp_add]
      exact mulM ih (jumpM t ht m)
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, fun q => ⟨_, (psiSummable q).hasSum, congrFun hμ q⟩⟩

private lemma psiNat (n : ℕ) : HasSum (psiTerm n) (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [show psiTerm 0 = fun _ => 0 by funext k; simp [psiTerm]]
  | succ n ih =>
    let u := fun k : ℕ => ((k : ℝ) + 1 + n)⁻¹
    have hu : Tendsto u atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp (show Tendsto (fun k : ℕ => (k : ℝ) + 1 + n) atTop atTop from
        tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
        (fun k => by linarith [(Nat.cast_nonneg (α := ℝ) n)]) tendsto_natCast_atTop_atTop)
    have he : psiTerm (↑(n + 1)) = fun k => psiTerm n k + (u k - u (k + 1)) := by
      funext k
      simp only [psiTerm, u]
      push_cast
      ring_nf
    rw [hasSum_iff_tendsto_nat_of_nonneg (psiNonneg _) _, he]
    simp only [Finset.sum_add_distrib, Finset.sum_range_sub', harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast]
    have h := ih.tendsto_sum_nat.add (tendsto_const_nhds (x := u 0) |>.sub hu)
    rw [sub_zero] at h
    rw [show u 0 = ((↑(n + 1) : ℝ))⁻¹ by simp [u, add_comm]] at h ⊢
    exact h

private def terms (z : ℝ) (n : ℕ) := z ^ (harmonic n : ℝ)

private lemma convergence {z : ℝ} (hz : 0 < z) :
    Summable (terms z) ↔ z < Real.exp (-1) := by
  rw [← Real.log_lt_iff_lt_exp hz]
  constructor
  · intro hs
    by_contra! h
    have bad : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
        (((summable_nat_add_iff 1).mpr hs).mul_left (Real.exp 1))
      intro n
      rw [terms, Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 1),
        ← Real.exp_add, Real.exp_le_exp]
      have hu := harmonic_le_one_add_log (n + 1)
      have hp : 0 ≤ (harmonic (n + 1) : ℝ) := by
        exact_mod_cast (harmonic_pos (Nat.succ_ne_zero n)).le
      push_cast at hu
      nlinarith
    have hs' : Summable (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa using bad)
    exact lt_irrefl _ (Real.summable_nat_rpow.mp hs')
  · intro h
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg hz.le _) ?_
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr h))
    intro n
    rw [terms, Real.rpow_def_of_pos hz,
      Real.rpow_def_of_pos (by positivity : 0 < (↑(n + 1) : ℝ)), Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonpos_right (log_add_one_le_harmonic n) (by linarith)

private lemma transform {z : ℝ} (hz : 0 < z) (hs : Summable (terms z))
    (μ : Law) (hlaw : TaggedLaw (-Real.log z) μ) :
    (μ : Measure I) {1} = 0 ∧
    Integrable (fun x : I => (1 - (x : ℝ))⁻¹) (μ : Measure I) ∧
    (∫ x : I, (1 - (x : ℝ))⁻¹ ∂μ) = ∑' n, terms z n := by
  let F := fun (n : ℕ) (x : I) => (x : ℝ) ^ n
  have hi (n : ℕ) : Integrable (F n) (μ : Measure I) :=
    (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn (n : ℕ) (x : I) : 0 ≤ F n x := pow_nonneg x.2.1 _
  have hm (n : ℕ) : (∫ x, F n x ∂μ) = terms z n := by
    obtain ⟨a, ha, h⟩ := hlaw n
    rw [ha.unique (psiNat n), neg_neg, NNReal.coe_natCast] at h
    simp only [Real.rpow_natCast] at h
    rw [terms, Real.rpow_def_of_pos hz]
    exact h
  have hzero : (μ : Measure I) {1} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm (ge_of_tendsto' hs.tendsto_atTop_zero fun n => ?_) measureReal_nonneg
    rw [← hm n]
    have h := setIntegral_le_integral (s := {(1 : I)}) (hi n) (Eventually.of_forall (hn n))
    rw [integral_singleton] at h
    simpa [F] using h
  have hsn : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    simp only [Real.norm_of_nonneg (hn _ _), hm]
    exact hs
  have he : (∫ x : I, (1 - (x : ℝ))⁻¹ ∂μ) = ∑' n, terms z n := by
    simp_rw [← hm]
    rw [integral_tsum_of_summable_integral_norm hi hsn]
    apply integral_congr_ae
    have hae : ∀ᵐ x ∂(μ : Measure I), x ≠ 1 := by
      rw [ae_iff]
      simpa using hzero
    filter_upwards [hae] with x hx
    exact (tsum_geometric_of_lt_one x.2.1
      (lt_of_le_of_ne x.2.2 (fun h => hx (Subtype.ext h)))).symm
  refine ⟨hzero, ?_, he⟩
  by_contra hnint
  rw [integral_undef hnint] at he
  exact (hs.tsum_pos (fun i => Real.rpow_nonneg hz.le _) 0 (Real.rpow_pos_of_pos hz _)).ne he

-- 由 Weierstrass 逼近定理，[0,1] 上的整数矩已能唯一确定概率分布。
private lemma uniqueLaw {t : ℝ} {μ ν : Law} (hμ : TaggedLaw t μ)
    (hν : TaggedLaw t ν) : μ = ν := by
  have hm (n : ℕ) : (∫ x : I, (x : ℝ) ^ n ∂μ) = ∫ x : I, (x : ℝ) ^ n ∂ν := by
    obtain ⟨a, ha, h⟩ := hμ n
    obtain ⟨b, hb, h'⟩ := hν n
    rw [ha.unique hb] at h
    simpa only [NNReal.coe_natCast, Real.rpow_natCast] using h.trans h'.symm
  have hi (ρ : Law) (f : C(I, ℝ)) : Integrable f (ρ : Measure I) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (ρ : Law) : Continuous (fun f : C(I, ℝ) => ∫ x, f x ∂ρ) := by
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub (hi ρ f) (hi ρ g)]
    simpa using norm_integral_le_of_norm_le_const (μ := (ρ : Measure I))
      (f := fun x => f x - g x) (C := ‖f - g‖)
      (Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  suffices (polynomialFunctions I : Set C(I, ℝ)) ⊆
      {g | (∫ x, g x ∂μ) = ∫ x, g x ∂ν} from
    closure_minimal this (isClosed_eq (hc μ) (hc ν))
      (continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)
  rw [polynomialFunctions_coe]
  rintro _ ⟨p, rfl⟩
  change (∫ x : I, p.eval (x : ℝ) ∂μ) = ∫ x : I, p.eval (x : ℝ) ∂ν
  have hp (ρ : Law) (p : Polynomial ℝ) :
      Integrable (fun x : I => p.eval (x : ℝ)) (ρ : Measure I) :=
    hi ρ (p.toContinuousMapOn I)
  induction p using Polynomial.induction_on' with
  | add p q ih ih' =>
    simp only [Polynomial.eval_add]
    rw [integral_add (hp μ p) (hp μ q), integral_add (hp ν p) (hp ν q), ih, ih']
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul, hm]

-- 将 Pochhammer 比值的幂分解为各指数因子的 Euler 近似。
private lemma hyperProd (t : ℝ) (m n : ℕ) :
    hyperTerm t m n =
      ∏ j ∈ Finset.range n, (1 + (-t / ((j : ℝ) + 1)) / m) ^ m := by
  rw [hyperTerm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hj]
  simp only [div_eq_mul_inv]
  field_simp
  ring

private lemma expProd {z : ℝ} (hz : 0 < z) (n : ℕ) :
    terms z n = ∏ j ∈ Finset.range n, Real.exp (Real.log z / ((j : ℝ) + 1)) := by
  rw [terms, Real.rpow_def_of_pos hz, harmonic]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, Finset.mul_sum, Real.exp_sum, div_eq_mul_inv]

private lemma hyperLimit {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Tendsto (fun m => hyperTerm (-Real.log z) m n) atTop (𝓝 (terms z n)) := by
  simp only [hyperProd, neg_neg, expProd hz]
  exact tendsto_finsetProd _ (fun j _ => Real.tendsto_one_add_div_pow_exp _)

private lemma hyperBound {z : ℝ} (hz : 0 < z) (hl : Real.log z < -1)
    {m : ℕ} (hm : -Real.log z < m) (n : ℕ) :
    ‖hyperTerm (-Real.log z) m n‖ ≤ terms z n := by
  have hm' : 0 < (m : ℝ) := by linarith
  have hpos (j : ℕ) : 0 ≤ 1 + Real.log z / ((j : ℝ) + 1) / m := by
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hm',
      le_div_iff₀ (by positivity : (0 : ℝ) < j + 1)]
    nlinarith [mul_nonneg hm'.le (Nat.cast_nonneg (α := ℝ) j)]
  rw [hyperProd, neg_neg, expProd hz, Real.norm_of_nonneg
    (Finset.prod_nonneg fun j _ => pow_nonneg (hpos j) m)]
  refine Finset.prod_le_prod (fun j _ => pow_nonneg (hpos j) m) fun j _ => ?_
  let x := Real.log z / ((j : ℝ) + 1)
  calc
    _ ≤ Real.exp (x / m) ^ m := by
      apply pow_le_pow_left₀ (hpos j)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp x := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm'.ne']

end
end OMA.S_mo_251368_c2

open OMA.S_mo_251368_c2

theorem OMA.solution : type_of% @OMA.S_mo_251368_c2.main := by
  intro z hz
  have hc := convergence hz
  constructor
  · exact (summable_nat_add_iff 1 (f := terms z)).trans hc
  intro h
  have hl := (Real.log_lt_iff_lt_exp hz).mpr h
  have hs := hc.mpr h
  have hg : 1 + ∑' n : ℕ, z ^ (harmonic (n + 1) : ℝ) = ∑' n, terms z n := by
    rw [hs.tsum_eq_zero_add]
    simp [terms]
  dsimp only
  rw [hg]
  refine ⟨?_, transform hz hs, ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := existsLaw (-Real.log z) (by linarith)
    exact ⟨μ, hμ, fun _ hν => uniqueLaw hν hμ⟩
  · exact fun m hm => hs.of_norm_bounded (hyperBound hz hl hm)
  · refine tendsto_tsum_of_dominated_convergence hs (hyperLimit hz) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-Real.log z))]
      with m hm
    exact hyperBound hz hl hm
