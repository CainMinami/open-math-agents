import OMAStatements.S_mo_296712_c2

open MeasureTheory Metric Filter Real Set
open scoped Topology
namespace OMA.S_mo_296712_c2
noncomputable section

/- 先计算正半轴上的高斯矩。反射到负半轴后，奇次项相消，偶次项加倍。 -/
private lemma half_eval (k : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ k * exp (-x ^ 2)) = halfMoment k := by
  simpa [halfMoment, Real.rpow_natCast, Real.rpow_two] using
    (integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k : ℝ)) (by norm_num) (by linarith))

private lemma full_eval (k : ℕ) :
    (∫ x : ℝ, x ^ k * exp (-x ^ 2)) = (1 + (-1 : ℝ) ^ k) * halfMoment k := by
  let f := fun x : ℝ => x ^ k * exp (-x ^ 2)
  have hf : Integrable f := by
    simpa [f, Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (k : ℝ)) (by norm_num) (by linarith))
  have h : (∫ x in Iic 0, f x) = ∫ x in Ioi 0, f (-x) := by
    simp
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf, compl_Ioi, h]
  have he : ∀ x, f (-x) = (-1 : ℝ) ^ k * f x := by
    intro x
    unfold f
    rw [neg_pow, neg_sq, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, show (∫ x in Ioi 0, f x) = halfMoment k from half_eval k]
  ring

variable {n : ℕ}

private lemma radial (m k : ℕ) :
    (∫ t : Ioi (0 : ℝ), t.val ^ k * exp (-t.val ^ 2) ∂Measure.volumeIoiPow m) =
      halfMoment (m + k) := by
  rw [← half_eval]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun x : ℝ => Real.toNNReal (x ^ m) • (x ^ k * exp (-x ^ 2)))]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hx).le _),
      smul_eq_mul, pow_add, mul_assoc]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private abbrev surf (n : ℕ) : Measure (S n) := (volume : Measure (E n)).toSphere

private lemma polar [NeZero n] (F : E n → ℝ) :
    (∫ x, F x) =
      ∫ z : S n × Ioi (0 : ℝ), F (z.2.val • z.1.val)
        ∂(surf n).prod (Measure.volumeIoiPow (n - 1)) := by
  let μ := (volume : Measure (E n))
  let e := homeomorphUnitSphereProd (E n)
  calc
    _ = ∫ x : ({0}ᶜ : Set (E n)), F x.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,
        restrict_compl_singleton]
    _ = _ := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun z => F (e.symm z).val)
      simpa only [e, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin] using h

private lemma cartesian (d : Fin n →₀ ℕ) :
    (∫ x : E n, (∏ i, x i ^ d i) * exp (-‖x‖ ^ 2)) =
      ∏ i, ((1 + (-1 : ℝ) ^ d i) * halfMoment (d i)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [← full_eval]
  rw [← integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => x ^ d i * exp (-x ^ 2))]
  apply integral_congr_ae
  filter_upwards with x
  rw [EuclideanSpace.real_norm_sq_eq, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib]

/- 同一高斯积分按坐标分解得到一维矩的乘积，按极坐标分解得到
球面矩乘以径向矩。后者严格为正，故可直接相除。 -/
private lemma monomial_eval [NeZero n] (d : Fin n →₀ ℕ) :
    (∫ u : S n, ∏ i, u.val i ^ d i ∂surf n) = weight d := by
  have hp : 0 < halfMoment (n - 1 + ∑ i, d i) := by
    unfold halfMoment
    exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))
  unfold weight
  rw [eq_div_iff hp.ne', ← cartesian, polar, ← radial,
    ← integral_prod_mul (fun u : S n => ∏ i, u.val i ^ d i)
      (fun t : Ioi (0 : ℝ) => t.val ^ (∑ i, d i) * exp (-t.val ^ 2))]
  apply integral_congr_ae
  filter_upwards with z
  have hz : 0 < z.2.val := z.2.property
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, norm_smul, Real.norm_eq_abs, abs_of_pos hz,
    mem_sphere_zero_iff_norm.mp z.1.property, mul_one]
  ring

private lemma value_eval [NeZero n] (p : Poly n) :
    value p = ∫ u : S n, MvPolynomial.eval (fun i => u.val i) p ∂surf n := by
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finsetSum]
  · unfold value
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, monomial_eval]
  · intro d _
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _

/- 标量递推。两个不动点为 0 和 1，区间 [1, 5/4] 在递推下保持不变。 -/
private lemma iterate_limit (f : ℕ → ℝ) (h0 : f 0 ∈ Icc (0 : ℝ) (5 / 4))
    (hs : ∀ k, f (k + 1) = f k * (1 - (1 - f k) ^ 2)) :
    (∀ k, 0 ≤ f k) ∧ Antitone f ∧
    Tendsto f atTop (𝓝 (if 1 ≤ f 0 then (1 : ℝ) else 0)) := by
  have hb : ∀ k, f k ∈ Icc (0 : ℝ) (5 / 4) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hs]
      obtain ⟨hl, hu⟩ := ih
      constructor
      · apply mul_nonneg hl
        nlinarith [sq_le_sq' (a := 1 - f k) (b := (1 : ℝ)) (by linarith) (by linarith)]
      · exact (mul_le_of_le_one_right hl (by nlinarith [sq_nonneg (1 - f k)])).trans hu
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro k
    rw [hs]
    exact mul_le_of_le_one_right (hb k).1 (sub_le_self _ (sq_nonneg _))
  refine ⟨fun k => (hb k).1, hm, ?_⟩
  let L := ⨅ k, f k
  have ht : Tendsto f atTop (𝓝 L) :=
    tendsto_atTop_ciInf hm ⟨0, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
  have hh : Tendsto (fun k => f (k + 1)) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat 1)
  simp_rw [hs] at hh
  have he : L = L * (1 - (1 - L) ^ 2) :=
    tendsto_nhds_unique hh (ht.mul (tendsto_const_nhds.sub ((tendsto_const_nhds.sub ht).pow 2)))
  have hfix : L = 0 ∨ L = 1 := by
    have h : L * (1 - L) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl h
    · right
      nlinarith
  split_ifs with h
  · have h1 : ∀ k, 1 ≤ f k := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [hs]
        have hprod : f k * (f k - 1) ≤ 1 := by nlinarith [(hb k).2]
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (sub_nonneg.mpr hprod)]
    have hL : 1 ≤ L := ge_of_tendsto ht (Eventually.of_forall h1)
    rwa [← hfix.resolve_left (by linarith)]
  · have hL : L ≤ f 0 := le_of_tendsto ht (Eventually.of_forall fun k => hm (Nat.zero_le k))
    rwa [← hfix.resolve_right (by linarith)]

private def testRow (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (u : S n) (i : Fin n)
    (k : ℕ) : ℝ := MvPolynomial.eval (fun j => u.val j) (factor A a r i k)

private lemma testRow_spec (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (u : S n) (i : Fin n)
    (ha : 0 ≤ a i) :
    (∀ k, 0 ≤ testRow A a r u i k) ∧ Antitone (testRow A a r u i) ∧
    Tendsto (testRow A a r u i) atTop
      (𝓝 (if |r * ∑ j, A i j * u.val j| ≤ a i then (1 : ℝ) else 0)) := by
  let y := r * ∑ j, A i j * u.val j
  let b := |r| * ∑ j, |A i j|
  have hy : |y| ≤ b := by
    unfold y b
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have hx : |u.val j| ≤ 1 := by
      simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.property] using
        PiLp.norm_apply_le u.val j
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hy2 : y ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hd : 0 < scaleRow A a r i := by unfold scaleRow; positivity
  have he : testRow A a r u i 0 = 1 + ((a i) ^ 2 - y ^ 2) / scaleRow A a r i := by
    simp [testRow, factor, y, div_eq_mul_inv]
  have h0 : testRow A a r u i 0 ∈ Icc (0 : ℝ) (5 / 4) := by
    rw [he, mem_Icc, ← sub_le_iff_le_add', ← le_sub_iff_add_le', le_div_iff₀ hd, div_le_iff₀ hd]
    have hsc : scaleRow A a r i = 4 * (1 + b ^ 2 + (a i) ^ 2) := rfl
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a i), sq_nonneg y]
  have heq : 1 ≤ testRow A a r u i 0 ↔ |y| ≤ a i := by
    rw [he, le_add_iff_nonneg_right, le_div_iff₀ hd, zero_mul, sub_nonneg, sq_le_sq,
      abs_of_nonneg ha]
  change _ ∧ _ ∧ Tendsto _ _ (𝓝 (if |y| ≤ a i then (1 : ℝ) else 0))
  simp_rw [← heq]
  apply iterate_limit _ h0
  intro k
  simp [testRow, factor]

private def productTest (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (k : ℕ) (u : S n) : ℝ :=
  ∏ i, testRow A a r u i k

private lemma product_cont (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    Continuous (productTest A a r k) := by
  unfold productTest
  apply continuous_finsetProd
  intro i _
  exact (MvPolynomial.continuous_eval (factor A a r i k)).comp
    (show Continuous (fun u : S n => fun j => u.val j) by fun_prop)

private lemma coeff_eval [NeZero n] (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    seriesCoeff A a r k = ∫ u : S n, productTest A a r k u ∂surf n := by
  rw [seriesCoeff, value_eval]
  simp only [map_prod, productTest, testRow]

private lemma product_limit (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (ha : ∀ i, 0 ≤ a i)
    (u : S n) :
    Tendsto (fun k => productTest A a r k u) atTop
      (𝓝 ((directions A a r).indicator (1 : S n → ℝ) u)) := by
  let v := fun i => if |r * ∑ j, A i j * u.val j| ≤ a i then (1 : ℝ) else 0
  have h : (directions A a r).indicator (1 : S n → ℝ) u = ∏ i, v i := by
    by_cases hu : u ∈ directions A a r
    · rw [indicator_of_mem hu, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ => if_pos (hu i)).symm
    · rw [indicator_of_notMem hu]
      unfold directions at hu
      simp only [mem_ofPred_eq, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi : v i = 0)).symm
  rw [h]
  exact tendsto_finsetProd _ fun i _ => (testRow_spec A a r u i (ha i)).2.2

/- 各行因子的乘积逐点递减，首项在紧球面上连续可积，可作支配函数。 -/
private lemma coeff_spec [NeZero n] (A : Mat n) (a : Fin n → ℝ) (r : ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∀ k, 0 ≤ deduction A a r k) ∧
    Tendsto (seriesCoeff A a r) atTop (𝓝 ((surf n).real (directions A a r))) := by
  have hi (k : ℕ) : Integrable (productTest A a r k) (surf n) :=
    (product_cont A a r k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (k : ℕ) (u : S n) : 0 ≤ productTest A a r k u :=
    Finset.prod_nonneg fun i _ => (testRow_spec A a r u i (ha i)).1 k
  have hm (u : S n) {j k : ℕ} (h : j ≤ k) : productTest A a r k u ≤ productTest A a r j u :=
    Finset.prod_le_prod (fun i _ => (testRow_spec A a r u i (ha i)).1 k)
      (fun i _ => (testRow_spec A a r u i (ha i)).2.1 h)
  constructor
  · intro k
    rw [deduction, sub_nonneg, coeff_eval, coeff_eval]
    exact integral_mono (hi _) (hi _) fun u => hm u (Nat.le_succ k)
  · have hs : MeasurableSet (directions A a r) := by
      rw [directions, ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
    rw [← integral_indicator_one hs]
    simp_rw [show seriesCoeff A a r = fun k => ∫ u : S n, productTest A a r k u ∂surf n
      from funext (coeff_eval A a r)]
    refine tendsto_integral_of_dominated_convergence (productTest A a r 0)
      (fun k => (hi k).aestronglyMeasurable) (hi 0) ?_
      (Eventually.of_forall (product_limit A a r ha))
    intro k
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (hp k u)]
    exact hm u (Nat.zero_le k)

end
end OMA.S_mo_296712_c2

open OMA.S_mo_296712_c2

/- 相邻两项之差非负，有限和相消后只需代入球面积分的极限。 -/
theorem OMA.solution : type_of% @OMA.S_mo_296712_c2.main := by
  intro n hn A _hA a r _hr ha
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hnn, ht⟩ := coeff_spec A a r ha
  have hsum : HasSum (deduction A a r)
      (seriesCoeff A a r 0 - (surf n).real (directions A a r)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    simp only [deduction, Finset.sum_range_sub']
    exact tendsto_const_nhds.sub ht
  refine ⟨hnn, hsum.summable, ?_⟩
  rw [hsum.tsum_eq, sub_sub_cancel, area]
