import OMAStatements.S_mo_296640_c2

open OMA.S_mo_296640_c2 MeasureTheory Set Filter
open scoped ENNReal Topology

/- Translate the simplex into the kernel of the coordinate sum.
Its image is compact and contains an open ball in this normed space. -/
private theorem mass (n : ℕ) (hn : 1 < n) :
    0 < simplexVolume n univ ∧ simplexVolume n univ < ∞ := by
  let : NeZero n := ⟨by omega⟩
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x i
      map_add' := by simp [Finset.sum_add_distrib]
      map_smul' := by simp [Finset.mul_sum] }
  have sur : Function.Surjective L := by
    intro r
    exact ⟨fun i => if i = 0 then r else 0, by simp [L]⟩
  have dim : Module.finrank ℝ L.ker = n-1 := by
    have q := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur] at q
    simp at q
    omega
  let b : Δ n := stdSimplex.barycenter
  let T : Δ n → L.ker := fun x => ⟨x.val - b.val, by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (x.property.2.trans b.property.2.symm)⟩
  have iso : Isometry T := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (x.val - b.val) (y.val - b.val) = dist x.val y.val
    exact dist_sub_right _ _ _
  have ball : Metric.ball (0 : L.ker) (n:ℝ)⁻¹ ⊆ T '' univ := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have mem : y.val + b.val ∈ stdSimplex ℝ (Fin n) := by
      constructor
      · intro i
        have bound := lt_of_le_of_lt (norm_le_pi_norm y.val i) hy
        rw [Real.norm_eq_abs] at bound
        change 0 ≤ y.val i + (Fintype.card (Fin n) : ℝ)⁻¹
        rw [Fintype.card_fin]
        linarith [(abs_lt.mp bound).1]
      · change L (y.val + b.val) = 1
        rw [map_add, LinearMap.mem_ker.mp y.property, zero_add]
        exact b.property.2
    exact ⟨⟨_,mem⟩, mem_univ _, Subtype.ext (add_sub_cancel_right _ _)⟩
  unfold simplexVolume
  rw [← iso.hausdorffMeasure_image (Or.inl (by positivity)) univ, ← dim]
  exact ⟨lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr
    (by positivity))) (measure_mono ball), (isCompact_univ.image iso.continuous).measure_lt_top⟩

private theorem supportCenter {n : ℕ} (I : Finset (Fin n)) (hi : I.Nonempty) (i : Fin n) :
    0 < (center n I hi).val i ↔ i ∈ I := by
  let : Nonempty (↥I) := Finset.Nonempty.to_subtype hi
  unfold OMA.S_mo_296640_c2.center
  change 0 < FunOnFinite.linearMap ℝ ℝ (fun j : I => j.val) (stdSimplex.barycenter (𝕜 := ℝ) (X := ↥I)).val i ↔ _
  rw [FunOnFinite.linearMap_apply_apply]
  constructor
  · intro h
    by_contra he
    have emp : (Finset.univ.filter fun j : I => j.val = i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun e => he (e ▸ j.property)
    rw [emp, Finset.sum_empty] at h
    exact lt_irrefl _ h
  · intro h
    apply Finset.sum_pos'
    · intro j _
      rw [stdSimplex.barycenter_apply]
      positivity
    exact ⟨⟨i,h⟩, by simp, by rw [stdSimplex.barycenter_apply]; positivity⟩

/- An interpolation construction on any compact metric space with
a finite nonzero measure giving zero mass to singletons. -/
private theorem extendData {X ι : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] (μ : Measure X)
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hm : 0 < μ univ)
    (p : ι → X) (hp : Function.Injective p) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂μ) = 1 ∧ ∀ i, g (p i) = v i := by
  classical
  let d (x : X) := ∏ i, dist x (p i)
  have dc : Continuous d := by unfold d; fun_prop
  have dn (x) : 0 ≤ d x := Finset.prod_nonneg (fun i _ => dist_nonneg)
  have dz (i) : d (p i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (dist_self _)
  have dp : ∀ᵐ x ∂μ, 0 < d x := by
    have hn : ∀ᵐ x ∂μ, ∀ i, x ≠ p i := by
      rw [ae_all_iff]
      intro i
      simp [ae_iff]
    filter_upwards [hn] with x hx
    exact Finset.prod_pos fun i _ => dist_pos.mpr (hx i)
  let H (x : X) := ∑ i, v i * ∏ j ∈ Finset.univ.erase i, dist x (p j) / dist (p i) (p j)
  have hc : Continuous H := by unfold H; fun_prop
  have hn (x) : 0 ≤ H x := Finset.sum_nonneg fun i _ => mul_nonneg (hv i)
    (Finset.prod_nonneg fun _ _ => div_nonneg dist_nonneg dist_nonneg)
  have he (i) : H (p i) = v i := by
    unfold H
    rw [Finset.sum_eq_single i]
    · refine (congrArg (v i * ·) (Finset.prod_eq_one ?_)).trans (mul_one _)
      intro j hj
      exact div_self (dist_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hj).1.symm))
    · intro j _ hji
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
        (by rw [dist_self, zero_div]), mul_zero]
    · simp
  have int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos : 0 < ∫ x, d x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg dn (int dc)]
    have hs : Function.support d =ᵐ[μ] (univ : Set X) := by
      filter_upwards [dp] with x hx
      exact propext (iff_of_true hx.ne' (mem_univ x))
    rw [measure_congr hs]
    exact hm
  let U (k : ℕ) (x : X) := H x / (1 + d x * k)
  have den (k : ℕ) (x : X) : 1 ≤ 1 + d x * k :=
    le_add_of_nonneg_right (mul_nonneg (dn x) (by positivity))
  have uc (k) : Continuous (U k) := hc.div (by fun_prop) (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (den k x)))
  have un (k x) : 0 ≤ U k x := div_nonneg (hn x) (zero_le_one.trans (den k x))
  have lim : Tendsto (fun k => ∫ x, U k x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence H (fun k => (uc k).aestronglyMeasurable)
      (int hc) ?_ ?_
    · intro k
      filter_upwards with x
      rw [Real.norm_of_nonneg (un k x)]
      exact div_le_self (hn x) (den k x)
    · filter_upwards [dp] with x hx
      have huge : Tendsto (fun k : ℕ => 1 + d x * k) atTop atTop :=
        tendsto_atTop_mono (fun k => le_add_of_nonneg_left zero_le_one)
          (tendsto_natCast_atTop_atTop.const_mul_atTop hx)
      exact huge.const_div_atTop _
  simp only [integral_zero] at lim
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  let c := (1 - ∫ x, U k x ∂μ) / (∫ x, d x ∂μ)
  have cp : 0 ≤ c := div_nonneg (sub_nonneg.mpr hk.le) pos.le
  refine ⟨fun x => U k x + c * d x, (uc k).add (continuous_const.mul dc),
    fun x => add_nonneg (un k x) (mul_nonneg cp (dn x)), ?_, ?_⟩
  · rw [integral_add (int (uc k)) ((int dc).const_mul c), integral_const_mul]
    unfold c
    rw [div_mul_cancel₀ _ pos.ne']
    ring
  · intro i
    simp [U, dz i, he i]

theorem OMA.solution : type_of% @OMA.S_mo_296640_c2.main := by
  intro n hn f hf
  let μ := simplexVolume n
  let : IsFiniteMeasure μ := ⟨(mass n hn).2⟩
  let : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _
    (show 0 < ((n-1:ℕ):ℝ) by exact_mod_cast (show 0 < n-1 by omega))
  let p := fun I : {I : Finset (Fin n) // I.Nonempty} =>
    OMA.S_mo_296640_c2.center n I.val I.property
  have hp : Function.Injective p := by
    intro I J eq
    apply Subtype.ext
    ext i
    rw [← supportCenter _ I.property, ← supportCenter _ J.property]
    change 0 < (p I).val i ↔ 0 < (p J).val i
    rw [eq]
  obtain ⟨g,hc,hnn,hi,he⟩ := extendData μ (mass n hn).1 p hp
    (fun I => f I.val) (fun I => hf.1 I.val)
  exact ⟨g,hc,hnn,hi,fun I hI => he ⟨I,hI⟩⟩
