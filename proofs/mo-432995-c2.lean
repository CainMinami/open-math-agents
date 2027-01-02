import OMAStatements.S_mo_432995_c2

open OMA.S_mo_432995_c2 MeasureTheory Module Filter Real
open scoped RealInnerProductSpace

namespace CrossPacking
noncomputable section

variable {n : ℕ}

/- 对半径 7/(10√n) 的球内的点，若两两距离至少为 1/√n，
则不同点的内积至多为 -1/(100n)。将全部内积相加即可限制点数。 -/
private lemma overlap {α : Type*} (s : Finset α) (u : α → Space n)
    (hs : ∀ i ∈ s, (n : ℝ) * ‖u i‖ ^ 2 ≤ 49 / 100)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (n : ℝ) * ‖u i - u j‖ ^ 2) :
    s.card ≤ 50 := by
  classical
  have h (i) (hi : i ∈ s) :
      ∑ j ∈ s, (100 * (n : ℝ)) * ⟪u i, u j⟫ ≤ 50 - (s.card : ℝ) := by
    calc
      _ ≤ ∑ j ∈ s, ((if i = j then (50 : ℝ) else 0) - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with hij
        · subst j
          rw [real_inner_self_eq_norm_sq]
          linarith [hs i hi]
        · have h' := hd i hi j hj hij
          rw [norm_sub_sq_real] at h'
          linarith [hs i hi, hs j hj]
      _ = _ := by simp [Finset.sum_sub_distrib, hi]
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq] at ht
  have hh : 0 ≤ (s.card : ℝ) * (50 - s.card) := le_trans (by positivity) ht
  by_contra! hc
  have : (50 : ℝ) < s.card := by exact_mod_cast hc
  nlinarith

/- 在格的基本域上积分平移后的示性函数之和。 -/
private lemma density (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (S : Set (Space n)) (hS : MeasurableSet S)
    (bound : ∀ x : Space n, ∀ s : Finset L, (∀ l ∈ s, (l : Space n) + x ∈ S) →
      s.card ≤ 50) :
    volume.real S ≤ 50 * ZLattice.covolume L := by
  classical
  let b := Free.chooseBasis ℤ L
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hD : IsAddFundamentalDomain L D volume := ZLattice.isAddFundamentalDomain b volume
  let : MeasurableVAdd L (Space n) := inferInstanceAs (MeasurableVAdd L.toAddSubgroup (Space n))
  let : VAddInvariantMeasure L (Space n) volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (Space n) volume)
  let f : Space n → ENNReal := S.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hS
  have h : volume S ≤ 50 * volume D := by
    have hvol : volume S = ∫⁻ x, f x := by
      simp [f, lintegral_indicator hS]
    rw [hvol, hD.lintegral_eq_tsum'', ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun (s : Finset L) => ?_
    change (∑ l ∈ s, ∫⁻ x in D, f ((l : Space n) + x)) ≤ _
    rw [← lintegral_finsetSum s (f := fun (l : L) x => f ((l : Space n) + x))
      (fun l _ => hf.comp (measurable_const.add measurable_id))]
    calc
      _ ≤ ∫⁻ _x in D, (50 : ENNReal) := by
        refine lintegral_mono fun x => ?_
        let t : Finset L := s.filter fun (l : L) => (l : Space n) + x ∈ S
        have ht := bound x t fun l hl => (Finset.mem_filter.mp hl).2
        change ∑ l ∈ s, f ((l : Space n) + x) ≤ 50
        simp only [f, Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        exact_mod_cast ht
      _ = _ := by simp
  have hfin : volume D ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hD]
  simpa [Measure.real, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) h

private def Successive (L : Submodule ℤ (Space n)) (v : Fin n → Space n) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
  ∀ i, ∀ x ∈ L, x ∉ Submodule.span ℝ (v '' Set.Iio i) → taxicab (v i) ≤ taxicab x

open InnerProductSpace

private lemma taxicab_sq (x : Space n) :
    taxicab x ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
  simpa [taxicab, EuclideanSpace.real_norm_sq_eq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |x i|)

private lemma taxicab_pos {x : Space n} (hx : x ≠ 0) : 0 < taxicab x := by
  have : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; exact h i)
  obtain ⟨i, hi⟩ := this
  exact Finset.sum_pos' (fun j _ => abs_nonneg (x j))
    ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩

/- 沿 Gram–Schmidt 正交基的第 i 个方向伸长第 i 个逐次极小值倍。
若 T x 是非零格点，以其最后一个非零坐标 k 为准，则
a k ≤ ‖T x‖₁ ≤ √n ‖T x‖₂ ≤ √n (a k) ‖x‖₂。 -/
private lemma stretch (L : Submodule ℤ (Space n)) (v : Fin n → Space n)
    (hv : Successive L v) :
    ∃ T : Space n →ₗ[ℝ] Space n, T.det = (∏ i, taxicab (v i)) ∧
      Function.Injective T ∧ ∀ x, T x ∈ L → T x ≠ 0 → 1 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
  classical
  let a := fun i => taxicab (v i)
  have ha (i) : 0 < a i := taxicab_pos (hv.1.ne_zero i)
  have hm : Monotone a := fun i j hij =>
    hv.2.2 i (v j) (hv.2.1 j) (hv.1.notMem_span_image (not_lt.mpr hij))
  have hr : finrank ℝ (Space n) = Fintype.card (Fin n) := finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis hr v
  let e := b.toBasis
  let T := e.constr ℝ (fun i => a i • e i)
  have hb (i) : T (e i) = a i • e i := e.constr_basis ℝ _ i
  have hdet : T.det = ∏ i, a i := by
    have h := e.det_comp T e
    rw [show T ∘ e = fun i => a i • e i from funext hb,
      AlternatingMap.map_smul_univ, e.det_self, smul_eq_mul, mul_one, mul_one] at h
    exact h.symm
  have hd : T.det ≠ 0 := hdet ▸ (Finset.prod_pos fun i _ => ha i).ne'
  refine ⟨T, hdet, (T.equivOfDetNeZero hd).injective, ?_⟩
  have coord (i) (x : Space n) : b.repr (T x) i = a i * b.repr x i := by
    have eq : (e.coord i).comp T = a i • e.coord i := by
      apply e.ext
      intro j
      rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
      by_cases h : j = i
      · rw [h]
      simp [Basis.coord_apply, Ne.symm h]
    simpa [e, Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply] using
      DFunLike.congr_fun eq x
  intro x hx hn
  let s := Finset.univ.filter (fun i => b.repr (T x) i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hn
    apply b.repr.injective
    rw [map_zero]
    ext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := s.max' hs
  have hk : b.repr (T x) k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hout : T x ∉ Submodule.span ℝ (v '' Set.Iio k) := by
    intro h
    apply hk
    refine Submodule.span_induction (p := fun y _ => b.repr y k = 0) ?_ ?_ ?_ ?_ h
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact gramSchmidtOrthonormalBasis_inv_triangular' hr v hj
    · simp
    · intro y z _ _ hy hz
      simp [hy, hz]
    · intro c y _ hy
      simp [hy]
  have hnorm : ‖T x‖ ^ 2 ≤ a k ^ 2 * ‖x‖ ^ 2 := by
    rw [← b.repr.norm_map (T x), ← b.repr.norm_map x,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : b.repr (T x) i = 0
    · rw [hi, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hik : i ≤ k := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [coord, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i).le (hm hik) 2) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (ha k))
  rw [mul_one]
  calc
    a k ^ 2 ≤ taxicab (T x) ^ 2 := pow_le_pow_left₀ (ha k).le (hv.2.2 k _ hx hout) 2
    _ ≤ (n : ℝ) * ‖T x‖ ^ 2 := taxicab_sq _
    _ ≤ (n : ℝ) * (a k ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

private def radius (n : ℕ) : ℝ := (7 / 10) / √(n : ℝ)

private lemma packing (hn : 0 < n) (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L] (v : Fin n → Space n) (hv : Successive L v) :
    (∏ i, taxicab (v i)) * volume.real (Metric.ball (0 : Space n) (radius n)) ≤
      50 * ZLattice.covolume L := by
  classical
  obtain ⟨T, hdet, hi, hsep⟩ := stretch L v hv
  let B := Metric.ball (0 : Space n) (radius n)
  have hS : MeasurableSet (T '' B) :=
    measurableSet_ball.image_of_continuousOn_injOn
      T.continuous_of_finiteDimensional.continuousOn hi.injOn
  have heq : volume.real (T '' B) = (∏ i, taxicab (v i)) * volume.real B := by
    have hpos : 0 < ∏ i, taxicab (v i) :=
      Finset.prod_pos fun i _ => taxicab_pos (hv.1.ne_zero i)
    rw [Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hdet, abs_of_pos hpos]
    rfl
  rw [← heq]
  apply density L _ hS
  intro x s hs
  choose! u hu hTu using hs
  apply overlap s u
  · intro i hi'
    have hnorm : ‖u i‖ < radius n := by simpa [B, Metric.mem_ball] using hu i hi'
    calc
      _ ≤ (n : ℝ) * radius n ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2) (by positivity)
      _ = _ := by
        rw [radius, div_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
  · intro i hi' j hj hij
    apply hsep
    · rw [map_sub, hTu i hi', hTu j hj, add_sub_add_right_eq_sub]
      exact L.sub_mem i.property j.property
    · rw [map_sub, hTu i hi', hTu j hj, add_sub_add_right_eq_sub]
      exact sub_ne_zero.mpr (fun h => hij (Subtype.ext h))

private def scale (n : ℕ) := radius n * √π

/- gain n 是 n! 乘以半径 7/(10√n) 的欧氏球体积。
重叠数上界为 50，因此相对于 Minkowski 原上界可改进 gain n / 50 倍。 -/
private def gain (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (scale n ^ n / Gamma ((n : ℝ) / 2 + 1))

private lemma gain_eq (hn : 0 < n) :
    gain n = (n.factorial : ℝ) * volume.real (Metric.ball (0 : Space n) (radius n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hr : 0 ≤ radius n := by unfold radius; positivity
  have hg := Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + 1 by positivity)
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), gain, scale, mul_pow, mul_div_assoc]

private lemma gain_pos (hn : 0 < n) : 0 < gain n := by
  have hg := Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + 1 by positivity)
  have hf := Nat.factorial_pos n
  unfold gain scale radius
  positivity

private lemma scale_bound (hn : 0 < n) :
    scale n ^ n ≤ exp 1 * scale (n + 2) ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : √((n : ℝ) + 2) ≤ exp (1 / (n : ℝ)) * √(n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hn'.le, sq, ← Real.exp_add]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp
      (1 / (n : ℝ) + 1 / (n : ℝ))) hn'.le
    exact le_trans (by field_simp; linarith) h
  have hs : scale n ≤ exp (1 / (n : ℝ)) * scale (n + 2) := by
    unfold scale radius
    push_cast
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow := pow_le_pow_left₀ (by unfold scale radius; positivity) hs n
  rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hn'.ne'] at hpow
  exact hpow

/- 用 Gamma 的递推式比较相隔两维的体积，分别控制奇数和偶数维。 -/
private lemma step (hn : 50 ≤ n) :
    (101 / 100 : ℝ) ^ 2 * gain n ≤ gain (n + 2) := by
  have hn' : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have hg := Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + 1 by positivity)
  have hf := Nat.factorial_pos n
  have hs : 0 < scale (n + 2) := by unfold scale radius; positivity
  have hs2 : scale (n + 2) ^ 2 = (49 / 100) * π / ((n : ℝ) + 2) := by
    unfold scale radius
    push_cast
    rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt pi_pos.le]
    ring
  have hnum : (101 / 100 : ℝ) ^ 2 * exp 1 * ((n : ℝ) / 2 + 1) ≤
      ((n : ℝ) + 1) * (49 / 100) * π := by
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg (α := ℝ) n),
      Real.exp_one_lt_d9, Real.pi_gt_three]
  calc
    _ ≤ (101 / 100 : ℝ) ^ 2 * ((n.factorial : ℝ) *
        (exp 1 * scale (n + 2) ^ n / Gamma ((n : ℝ) / 2 + 1))) := by
      unfold gain
      gcongr
      exact scale_bound (by omega)
    _ = ((n.factorial : ℝ) * scale (n + 2) ^ n /
          (((n : ℝ) / 2 + 1) * Gamma ((n : ℝ) / 2 + 1))) *
          ((101 / 100 : ℝ) ^ 2 * exp 1 * ((n : ℝ) / 2 + 1)) := by
      field_simp
    _ ≤ ((n.factorial : ℝ) * scale (n + 2) ^ n /
          (((n : ℝ) / 2 + 1) * Gamma ((n : ℝ) / 2 + 1))) *
          (((n : ℝ) + 1) * (49 / 100) * π) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = gain (n + 2) := by
      rw [gain, Nat.factorial_succ, Nat.factorial_succ, pow_add, hs2]
      push_cast
      rw [show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring,
        Real.Gamma_add_one (show (n : ℝ) / 2 + 1 ≠ 0 by positivity)]
      field_simp
      ring

private lemma gain_tendsto : Tendsto gain atTop atTop := by
  let c := min (gain 50) (gain 51 / (101 / 100))
  have hc : 0 < c := lt_min (gain_pos (by decide))
    (div_pos (gain_pos (by decide)) (by norm_num))
  apply (tendsto_add_atTop_iff_nat 50).mp
  refine tendsto_atTop_mono (f := fun n => c * (101 / 100 : ℝ) ^ n) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 101 / 100)).const_mul_atTop hc)
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, mul_one] using (min_le_left (gain 50) (gain 51 / (101 / 100)))
  | one =>
    rw [pow_one]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 101 / 100)).mp (min_le_right _ _)
  | more m ih _ =>
    rw [pow_add, ← mul_assoc, mul_comm, show m + 2 + 50 = m + 50 + 2 by omega]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (step (by omega))

private lemma cross_volume (hn : 0 < n) :
    volume.real (crossPolytope n) = 2 ^ n / (n.factorial : ℝ) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hm : MeasurableSet (crossPolytope n) := by
    unfold crossPolytope taxicab
    exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.real, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hm.nullMeasurableSet]
  have h := MeasureTheory.volume_sum_rpow_le (Fin n) (le_refl (1 : ℝ)) 1
  simp only [div_one, Real.rpow_one, ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
    Real.Gamma_nat_eq_factorial, one_add_one_eq_two, Real.Gamma_two, mul_one] at h
  change (volume {x : Fin n → ℝ | ∑ i, |x i| ≤ 1}).toReal = _
  rw [h, ENNReal.toReal_ofReal (by positivity)]

private lemma independent {v : Fin n → Space n}
    (h : ∀ i, v i ∉ Submodule.span ℝ (v '' Set.Iio i)) : LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let s := Finset.univ.filter fun j => g j ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := s.max' hs
  have hk : g k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  let W := Submodule.span ℝ (v '' Set.Iio k)
  have hm : ∑ j ∈ Finset.univ.erase k, g j • v j ∈ W := by
    refine Submodule.sum_mem W fun j hj => ?_
    by_cases hj' : g j = 0
    · simp [hj']
    have hjk : j ≤ k := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    exact W.smul_mem _ (Submodule.subset_span
      ⟨j, lt_of_le_of_ne hjk (Finset.mem_erase.mp hj).1, rfl⟩)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hg
  apply h k
  apply (W.smul_mem_iff hk).mp
  rw [eq_neg_of_add_eq_zero_left hg]
  exact W.neg_mem hm

private lemma discrete_length {L : Submodule ℤ (Space n)}
    (hZ : ∀ x ∈ L, ∀ i, ∃ z : ℤ, x i = (z : ℝ)) {x} (hx : x ∈ L) :
    ∃ m : ℕ, taxicab x = (m : ℝ) := by
  choose z hz using hZ x hx
  refine ⟨∑ i, (z i).natAbs, ?_⟩
  rw [taxicab, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/- 满秩保证每一步都还有空间外的格点，整坐标保证最短长度取得。 -/
private lemma greedy (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hZ : ∀ x ∈ L, ∀ i, ∃ z : ℤ, x i = (z : ℝ)) :
    ∃ v, Successive L v := by
  classical
  have pick (i : Fin n) (w : Set.Iio i → Space n) :
      ∃ x ∈ L, x ∉ Submodule.span ℝ (Set.range w) ∧
        ∀ y ∈ L, y ∉ Submodule.span ℝ (Set.range w) → taxicab x ≤ taxicab y := by
    let W := Submodule.span ℝ (Set.range w)
    have hex : ∃ x ∈ L, x ∉ W := by
      by_contra! hall
      have htop : W = ⊤ := by
        apply top_unique
        rw [← IsZLattice.span_top (K := ℝ) (L := L)]
        exact Submodule.span_le.mpr hall
      have hle := finrank_le_of_span_eq_top (v := w) htop
      rw [finrank_euclideanSpace, Fintype.card_fin] at hle
      have hc : Fintype.card (Set.Iio i) = i.val := by
        rw [← Set.toFinset_card, Set.toFinset_Iio, Fin.card_Iio]
      exact (not_le.mpr i.isLt) (hle.trans_eq hc)
    let P := fun m : ℕ => ∃ x ∈ L, x ∉ W ∧ taxicab x = (m : ℝ)
    have hp : ∃ m, P m := by
      obtain ⟨x, hx, hW⟩ := hex
      obtain ⟨m, hm⟩ := discrete_length hZ hx
      exact ⟨m, x, hx, hW, hm⟩
    obtain ⟨x, hx, hW, hm⟩ := Nat.find_spec hp
    refine ⟨x, hx, hW, fun y hy hy' => ?_⟩
    obtain ⟨k, hk⟩ := discrete_length hZ hy
    rw [hm, hk]
    exact_mod_cast Nat.find_min' hp (show P k from ⟨y, hy, hy', hk⟩)
  let F := fun (i : Fin n) (f : ∀ j : Fin n, j < i → Space n) =>
    (pick i (fun j => f j.val j.property)).choose
  let v : Fin n → Space n := wellFounded_lt.fix (C := fun _ => Space n) F
  have spec (i : Fin n) : v i ∈ L ∧ v i ∉ Submodule.span ℝ (v '' Set.Iio i) ∧
      ∀ x ∈ L, x ∉ Submodule.span ℝ (v '' Set.Iio i) → taxicab (v i) ≤ taxicab x := by
    have hv : v i = F i (fun j _ => v j) := WellFounded.fix_eq _ _ _
    rw [hv, Set.image_eq_range]
    exact (pick i (fun j => v j.val)).choose_spec
  exact ⟨v, independent (fun i => (spec i).2.1), fun i => (spec i).1, fun i => (spec i).2.2⟩

private lemma minima_eq {L : Submodule ℤ (Space n)} {v : Fin n → Space n}
    (hv : Successive L v) (i : Fin n) : minimumAt L i = taxicab (v i) := by
  let U := fun r => Submodule.span ℝ {x : Space n | x ∈ L ∧ taxicab x ≤ r}
  let S := {r : ℝ | 0 ≤ r ∧ i.val < finrank ℝ (U r)}
  have hm : taxicab (v i) ∈ S := by
    refine ⟨(taxicab_pos (hv.1.ne_zero i)).le, ?_⟩
    let w := fun j : Set.Iic i => v j.val
    have hle : Submodule.span ℝ (Set.range w) ≤ U (taxicab (v i)) := by
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨hv.2.1 j.val, hv.2.2 j.val _ (hv.2.1 i)
        (hv.1.notMem_span_image (not_lt.mpr (show j.val ≤ i from j.property)))⟩
    have hw : LinearIndependent ℝ w := hv.1.comp _ Subtype.val_injective
    apply lt_of_lt_of_le _ (Submodule.finrank_mono hle)
    rw [finrank_span_eq_card hw, ← Set.toFinset_card, Set.toFinset_Iic, Fin.card_Iic]
    exact Nat.lt_succ_self _
  change sInf S = _
  apply le_antisymm (csInf_le (show BddBelow S from ⟨0, fun _ hr => hr.1⟩) hm)
  apply le_csInf ⟨_, hm⟩
  intro r hr
  by_contra! hlt
  have hle : U r ≤ Submodule.span ℝ (v '' Set.Iio i) := by
    apply Submodule.span_le.mpr
    intro x hx
    by_contra hx'
    exact hlt.not_ge ((hv.2.2 i x hx.1 hx').trans hx.2)
  have hdim := hr.2.trans_le (Submodule.finrank_mono hle)
  have hw : LinearIndependent ℝ (fun j : Set.Iio i => v j.val) :=
    hv.1.comp _ Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hw,
    ← Set.toFinset_card, Set.toFinset_Iio, Fin.card_Iio] at hdim
  exact (lt_irrefl _ hdim)

end
end CrossPacking

open CrossPacking

theorem OMA.solution : type_of% @OMA.S_mo_432995_c2.main := by
  intro A _hA
  filter_upwards [eventually_gt_atTop (0 : ℕ), gain_tendsto.eventually (eventually_ge_atTop (A * 50))]
    with n hn hg
  intro L _ _ hZ
  obtain ⟨v, hv⟩ := greedy L hZ
  simp_rw [minima_eq hv, cross_volume hn]
  have hpack := packing hn L v hv
  change A * 50 ≤ gain n at hg
  rw [gain_eq hn] at hg
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp : 0 < ∏ i, taxicab (v i) := Finset.prod_pos fun i _ => taxicab_pos (hv.1.ne_zero i)
  have h : A * (∏ i, taxicab (v i)) ≤ (n.factorial : ℝ) * ZLattice.covolume L := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 50)
    calc
      _ = A * 50 * (∏ i, taxicab (v i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg hp.le
      _ = (n.factorial : ℝ) * ((∏ i, taxicab (v i)) *
            volume.real (Metric.ball (0 : Space n) (radius n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpack hf.le
      _ = _ := by ring
  calc
    _ ≤ ((n.factorial : ℝ) * ZLattice.covolume L) * (2 ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

