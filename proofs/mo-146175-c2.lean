import OMAStatements.S_mo_146175_c2

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace OMA.S_mo_146175_c2
noncomputable section

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Sample (n : ℕ) := Fin n × Fin n → ℝ

private lemma herm {A : Mat n} (hA : A.IsHermitian) (ε : ℝ) (x : Sample n) :
    (perturbed A ε x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [perturbed, min_comm j i, max_comm j i, hA.apply]

private lemma eig {M : Mat n} (hM : M.IsHermitian) (i : Fin n) :
    M.toEuclideanLin (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  change (M *ᵥ ⇑(hM.eigenvectorBasis i)) j =
    (hM.eigenvalues i : ℂ) * hM.eigenvectorBasis i j
  rw [hM.mulVec_eigenvectorBasis, Pi.smul_apply, Complex.real_smul]

private def residual (M : Mat n) (a : ℝ) (u : Vec n) : Vec n :=
  M.toEuclideanLin u - (a : ℂ) • u

/-- 对单位长度以上的近似特征向量，用 Parseval 等式找出附近的真特征值。 -/
private lemma near_eigenvalue {M : Mat n} (hM : M.IsHermitian)
    {w : Vec n} {a d : ℝ} (hw : 1 ≤ ‖w‖) (hr : ‖residual M a w‖ < d) :
    ∃ i, |hM.eigenvalues i - a| < d := by
  by_contra! h
  have hd := (norm_nonneg _).trans_lt hr
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hle : d ^ 2 * ‖w‖ ^ 2 ≤ ‖residual M a w‖ ^ 2 := by
    rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right w,
      ← hM.eigenvectorBasis.sum_sq_norm_inner_right (residual M a w), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [residual, inner_sub_right, ← hsym (hM.eigenvectorBasis i) w,
      eig hM, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (h i) 2) (sq_nonneg _)
  have hs : d ^ 2 ≤ d ^ 2 * ‖w‖ ^ 2 :=
    le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hw)
  exact (not_lt.mpr (hs.trans hle)) (pow_lt_pow_left₀ hr (norm_nonneg _) (by decide))

/-- 在坐标 k 上可见的近似特征向量。 -/
private def visible (M : Mat n) (k : Fin n) (a d : ℝ) : Prop :=
  ∃ u : Vec n, ‖u‖ = 1 ∧ 1 ≤ (n : ℝ) * ‖u k‖ ^ 2 ∧ ‖residual M a u‖ < d

/-- 另一个近似特征向量在 k 处为零，因此改变第 k 个对角元不会影响其残差。 -/
private def bad (A : Mat n) (ε d : ℝ) (k : Fin n) : Set (Sample n) :=
  {x | ∃ a : ℝ, visible (perturbed A ε x) k a d ∧
    ∃ w : Vec n, w k = 0 ∧ 1 ≤ ‖w‖ ∧ ‖residual (perturbed A ε x) a w‖ < d}

private lemma bad_open (A : Mat n) (ε d : ℝ) (k : Fin n) : IsOpen (bad A ε d k) := by
  have hM : Continuous (perturbed A ε) := by
    apply continuous_matrix
    intro i j
    simp only [perturbed, of_apply]
    fun_prop
  have hc (a : ℝ) (u : Vec n) : Continuous (fun x => ‖residual (perturbed A ε x) a u‖) := by
    refine Continuous.norm (Continuous.sub ?_ continuous_const)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
      (hM.matrix_mulVec (continuous_const (y := ⇑u)))
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨a, ⟨u, hu, hk, hr⟩, w, hw, hw', hr'⟩
  filter_upwards [(isOpen_lt (hc a u) continuous_const).mem_nhds hr,
    (isOpen_lt (hc a w) continuous_const).mem_nhds hr'] with y hy hy'
  exact ⟨a, ⟨u, hu, hk, hy⟩, w, hw, hw', hy'⟩

private lemma large_coord (u : Vec n) (hu : ‖u‖ = 1) :
    ∃ k, 1 ≤ (n : ℝ) * ‖u k‖ ^ 2 := by
  have hsum : ∑ i, ‖u i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hn : Finset.univ.Nonempty (α := Fin n) := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖ ^ 2) hn
  refine ⟨k, ?_⟩
  calc
    1 = ∑ i, ‖u i‖ ^ 2 := hsum.symm
    _ ≤ ∑ _i : Fin n, ‖u k‖ ^ 2 := Finset.sum_le_sum hk
    _ = _ := by simp

private lemma small_gap_bad {A : Mat n} {ε d : ℝ} {x : Sample n}
    (hM : (perturbed A ε x).IsHermitian) {i j : Fin n} (hne : i ≠ j)
    (hgap : |hM.eigenvalues i - hM.eigenvalues j| < d) :
    ∃ k, x ∈ bad A ε d k := by
  let u := hM.eigenvectorBasis i
  let v := hM.eigenvectorBasis j
  have hu : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hv : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one j
  obtain ⟨k, hk⟩ := large_coord u hu
  have huk : u k ≠ 0 := by
    intro h
    norm_num [h] at hk
  let c := v k / u k
  refine ⟨k, hM.eigenvalues i, ⟨u, hu, hk, ?_⟩, v - c • u, ?_, ?_, ?_⟩
  · rw [residual, show (perturbed A ε x).toEuclideanLin u = _ from eig hM i,
      show hM.eigenvectorBasis i = u from rfl, sub_self, norm_zero]
    exact (abs_nonneg _).trans_lt hgap
  · simp [c, div_mul_cancel₀ _ huk]
  · have h := norm_inner_le_norm (𝕜 := ℂ) v (v - c • u)
    rw [inner_sub_right, inner_smul_right, show ⟪v, u⟫_ℂ = 0 from
      hM.eigenvectorBasis.inner_eq_zero hne.symm, show ⟪v, v⟫_ℂ = 1 from
      hM.eigenvectorBasis.inner_eq_one j, mul_zero, sub_zero, norm_one, hv, one_mul] at h
    exact h
  · have he : residual (perturbed A ε x) (hM.eigenvalues i) (v - c • u) =
        ((hM.eigenvalues j : ℂ) - hM.eigenvalues i) • v := by
      unfold residual u v
      rw [map_sub, map_smul, eig hM i, eig hM j, smul_sub, sub_smul, smul_comm c]
      abel
    rw [he, norm_smul, hv, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm]
    exact hgap

private def family (A : Mat n) (ε : ℝ) (x : Sample n) (k : Fin n) (t : ℝ) :=
  perturbed A ε (Function.update x (k, k) t)

private lemma change_diag (A : Mat n) (ε : ℝ) (x : Sample n) (k : Fin n)
    (t s : ℝ) (v : Vec n) :
    (family A ε x k t).toEuclideanLin v - (family A ε x k s).toEuclideanLin v =
      EuclideanSpace.single k ((ε : ℂ) * ((t - s : ℝ) : ℂ) * v k) := by
  have hm : family A ε x k t - family A ε x k s =
      Matrix.single k k ((ε : ℂ) * ((t - s : ℝ) : ℂ)) := by
    ext i j
    by_cases h : k = i ∧ k = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [family, perturbed]
      ring
    · have h' : (min i j, max i j) ≠ (k, k) := by
        simp only [ne_eq, Prod.mk.injEq]
        rintro ⟨hl, hh⟩
        apply h
        exact ⟨le_antisymm (hl ▸ min_le_left i j) (hh ▸ le_max_left i j),
          le_antisymm (hl ▸ min_le_right i j) (hh ▸ le_max_right i j)⟩
      simp [family, perturbed, Function.update_of_ne h', h]
  rw [← LinearMap.sub_apply, ← map_sub, hm]
  change WithLp.toLp 2 (Matrix.single k k _ *ᵥ ⇑v) = _
  rw [Matrix.single_mulVec]
  rfl

/-- 两个对角元取值若产生相近的可见近似特征值，则两者的距离受残差控制。 -/
private lemma diameter {A : Mat n} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    {x : Sample n} {k : Fin n} {t s a b d : ℝ}
    (ht : visible (family A ε x k t) k a d) (hs : visible (family A ε x k s) k b d)
    (hab : |a - b| ≤ 2 * d) :
    |t - s| ≤ 4 * d * n / ε := by
  obtain ⟨u, hu, huk, hru⟩ := ht
  obtain ⟨v, hv, hvk, hrv⟩ := hs
  let M := family A ε x k
  have hsym : (M t).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm hA ε _)
  have he : ⟪u, (M t).toEuclideanLin v - (M s).toEuclideanLin v⟫_ℂ =
      (⟪residual (M t) a u, v⟫_ℂ - ⟪u, residual (M s) b v⟫_ℂ) +
      ((a - b : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
    rw [residual, residual, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsym u v, Complex.ofReal_sub]
    ring
  have hb : ‖⟪u, (M t).toEuclideanLin v - (M s).toEuclideanLin v⟫_ℂ‖ ≤ 4 * d := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have huv : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by simpa [hu, hv] using norm_inner_le_norm (𝕜 := ℂ) u v
    calc
      _ ≤ (‖residual (M t) a u‖ * ‖v‖ + ‖u‖ * ‖residual (M s) b v‖) + |a - b| * 1 :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
          (norm_inner_le_norm _ _))) (mul_le_mul_of_nonneg_left huv (abs_nonneg _))
      _ ≤ _ := by rw [hu, hv]; unfold M; linarith only [hru, hrv, hab]
  unfold M at hb
  rw [change_diag, EuclideanSpace.inner_single_right, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε,
    RCLike.norm_conj] at hb
  have hprod : 1 ≤ (n : ℝ) * (‖v k‖ * ‖u k‖) := by
    rcases le_total ‖u k‖ ‖v k‖ with h|h
    · rw [sq] at huk
      exact huk.trans (by gcongr)
    · rw [sq] at hvk
      exact hvk.trans (by gcongr)
  rw [le_div_iff₀ hε]
  calc
    _ ≤ |t - s| * ε * ((n : ℝ) * (‖v k‖ * ‖u k‖)) :=
      le_mul_of_one_le_right (by positivity) hprod
    _ = ε * |t - s| * ‖v k‖ * ‖u k‖ * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

private lemma gaussian_bound {S : Set ℝ} {r : ℝ}
    (h : ∀ t ∈ S, ∀ s ∈ S, |t - s| ≤ r) :
    gaussianReal 0 1 S ≤ ENNReal.ofReal (2 * r) := by
  rcases S.eq_empty_or_nonempty with hS|⟨s, hs⟩
  · simp [hS]
  have hsub : S ⊆ Set.Icc (s - r) (s + r) := by
    intro t ht
    obtain ⟨hl, hu⟩ := abs_le.mp (h t ht s hs)
    constructor <;> linarith
  have hpdf (y : ℝ) : gaussianPDF 0 1 y ≤ 1 := by
    rw [gaussianPDF, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
  refine (measure_mono hsub).trans ?_
  rw [gaussianReal_apply 0 one_ne_zero]
  calc
    _ ≤ ∫⁻ _ in Set.Icc (s - r) (s + r), (1 : ℝ≥0∞) := lintegral_mono hpdf
    _ = _ := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring

private lemma union_bound {α : Type} [MeasurableSpace α] (μ : Measure α)
    (S : Fin n → Set α) (r : ℝ) (h : ∀ i, μ (S i) ≤ ENNReal.ofReal r) :
    μ (⋃ i, S i) ≤ ENNReal.ofReal (n * r) := by
  refine (measure_iUnion_fintype_le μ S).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal r := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-- 固定其余坐标。以第 k 个对角扰动为零时的 n 个特征值为中心，对坏事件分类。 -/
private lemma section_bound {A : Mat n} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (d : ℝ) (k : Fin n) (x : Sample n) :
    gaussianReal 0 1 {t | Function.update x (k, k) t ∈ bad A ε d k} ≤
      ENNReal.ofReal (n * (2 * (4 * d * n / ε))) := by
  let M := family A ε x k
  have hB : (M 0).IsHermitian := herm hA ε _
  let S (i : Fin n) := {t | ∃ a : ℝ, visible (M t) k a d ∧ |hB.eigenvalues i - a| < d}
  have hsub : {t | Function.update x (k, k) t ∈ bad A ε d k} ⊆ ⋃ i, S i := by
    rintro t ⟨a, hu, w, hwk, hw, hr⟩
    have hmw : (M t).toEuclideanLin w = (M 0).toEuclideanLin w := by
      apply sub_eq_zero.mp
      rw [show M = family A ε x k from rfl, change_diag, hwk, mul_zero]
      simp
    have hr' : ‖residual (M 0) a w‖ < d := by
      rw [residual, ← hmw]
      exact hr
    obtain ⟨i, hi⟩ := near_eigenvalue hB hw hr'
    exact Set.mem_iUnion.mpr ⟨i, a, hu, hi⟩
  refine (measure_mono hsub).trans (union_bound _ S _ fun i => gaussian_bound ?_)
  rintro t ⟨a, ht, ha⟩ s ⟨b, hs, hb⟩
  apply diameter hA hε ht hs
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  rw [abs_le]
  constructor <;> linarith

/-- 用乘积测度的单坐标边缘积分把截面上的估计推广到全空间。 -/
private lemma integrate_section {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → ℝ)) (hS : MeasurableSet S) (i : ι) (r : ℝ≥0∞)
    (h : ∀ x : ι → ℝ, gaussianReal 0 1 {t | Function.update x i t ∈ S} ≤ r) :
    Measure.pi (fun _ : ι => gaussianReal 0 1) S ≤ r := by
  let μ := fun _ : ι => gaussianReal 0 1
  let f := S.indicator (1 : (ι → ℝ) → ℝ≥0∞)
  let g := fun _ : ι → ℝ => r
  have hf : Measurable f := measurable_one.indicator hS
  have hfg : lmarginal μ {i} f ≤ lmarginal μ {i} g := by
    rw [lmarginal_singleton, lmarginal_singleton]
    intro x
    change (∫⁻ t, S.indicator 1 (Function.update x i t) ∂gaussianReal 0 1) ≤
      ∫⁻ _t, r ∂gaussianReal 0 1
    simp_rw [← Set.indicator_comp_right (Function.update x i)]
    change (∫⁻ t, ((Function.update x i) ⁻¹' S).indicator 1 t ∂gaussianReal 0 1) ≤ _
    rw [lintegral_indicator_one (hS.preimage (measurable_update x)), lintegral_const,
      measure_univ, mul_one]
    exact h x
  have hm := lintegral_le_of_lmarginal_le {i} hf (measurable_const (a := r)) hfg
  simpa only [f, μ, lintegral_indicator_one hS, lintegral_const, measure_univ, mul_one] using hm

private lemma bound_all {A : Mat n} (hA : A.IsHermitian) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    let d := δ * (ε / (8 * ((n : ℝ) + 1) ^ 3))
    Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1) (⋃ k, bad A ε d k) ≤
      ENNReal.ofReal δ := by
  intro d
  let r : ℝ := n * (2 * (4 * d * n / ε))
  have hnr : n * r ≤ δ := by
    calc
      (n : ℝ) * r = δ * (n : ℝ) ^ 3 / ((n : ℝ) + 1) ^ 3 := by
        unfold r d
        field_simp
        ring
      _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        gcongr
        linarith
  refine le_trans (union_bound _ _ r ?_) (ENNReal.ofReal_le_ofReal hnr)
  intro k
  exact integrate_section _ (bad_open A ε d k).measurableSet (k, k) _
    (section_bound hA hε d k)

private lemma sorted_gap {A : Mat n} (hA : A.IsHermitian) {ε d : ℝ} {x : Sample n}
    (hx : x ∈ (⋃ k, bad A ε d k)ᶜ) :
    ∃ h : (perturbed A ε x).IsHermitian,
      ∀ i j : Fin (Fintype.card (Fin n)), i < j →
        d ≤ h.eigenvalues₀ i - h.eigenvalues₀ j := by
  let h := herm hA ε x
  refine ⟨h, ?_⟩
  intro i j hij
  by_contra! hlt
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hg : |h.eigenvalues (e i) - h.eigenvalues (e j)| < d := by
    change |h.eigenvalues₀ (e.symm (e i)) - h.eigenvalues₀ (e.symm (e j))| < d
    rw [e.symm_apply_apply, e.symm_apply_apply,
      abs_of_nonneg (sub_nonneg.mpr (h.eigenvalues₀_antitone hij.le))]
    exact hlt
  exact hx (Set.mem_iUnion.mpr (small_gap_bad h (e.injective.ne hij.ne) hg))

end
end OMA.S_mo_146175_c2

open OMA.S_mo_146175_c2

theorem OMA.solution : type_of% @OMA.S_mo_146175_c2.main := by
  intro n
  refine ⟨fun ε => ε / (8 * ((n : ℝ) + 1) ^ 3), fun ε hε => ⟨by positivity, le_rfl⟩, ?_⟩
  intro A hA ε hε δ hδ _
  let d := δ * (ε / (8 * ((n : ℝ) + 1) ^ 3))
  let μ := Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
  have hm : MeasurableSet (⋃ k, bad A ε d k) :=
    (isOpen_iUnion fun k => bad_open A ε d k).measurableSet
  have hb : 1 - ENNReal.ofReal δ ≤ μ (⋃ k, bad A ε d k)ᶜ := by
    rw [prob_compl_eq_one_sub hm]
    exact tsub_le_tsub_left (bound_all hA hε hδ) _
  exact hb.trans (measure_mono fun _ hx => sorted_gap hA hx)
