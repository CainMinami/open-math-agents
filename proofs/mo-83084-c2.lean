import OMAStatements.S_mo_83084_c2

open MeasureTheory Matrix OMA.S_mo_83084_c2
open scoped MatrixOrder
variable {n : ℕ}

private theorem valid (x : Rows n) (hx : x ∈ region n) :
    (Matrix.of (corr x)).PosSemidef ∧ ∀ i, corr x i i = 1 := by
  constructor
  · let B := Matrix.of (fun i j => x i j / Real.sqrt (energy x i))
    have he : Matrix.of (corr x) = B * Bᴴ := by
      ext i j
      simp [B, Matrix.mul_apply, corr, div_mul_div_comm, Finset.sum_div]
    rw [he]
    exact posSemidef_self_mul_conjTranspose B
  · intro i
    change energy x i / (_ * _) = 1
    rw [Real.mul_self_sqrt (hx i).1.le, div_self (hx i).1.ne']

private theorem ontoCorr (a : Correlation n) : ∃ x ∈ region n, corr x = a.val := by
  obtain ⟨B, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.property.1.nonneg
  let x : Rows n := fun i j => B j i
  have h (i j : Fin n) : (∑ k, x i k * x j k) = a.val i j := by
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hb
    simpa [star_eq_conjTranspose, Matrix.mul_apply, x] using e.symm
  have he (i : Fin n) : energy x i = 1 := (h i i).trans (a.property.2 i)
  refine ⟨x, fun i => by rw [he]; norm_num, ?_⟩
  funext i j
  simp [corr, he, h]

private theorem regionOpen (n : ℕ) : IsOpen (region n) := by
  unfold region
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous (fun x : Rows n => energy x i) := by unfold energy; fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private theorem finiteRegion (μ : Measure (Rows n)) [μ.IsAddHaarMeasure] :
    μ (region n) ≠ ⊤ := by
  refine (measure_mono (t := Metric.closedBall (0 : Rows n) 2) ?_ |>.trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  have h : x i j * x i j ≤ energy x i :=
    Finset.single_le_sum (f := fun k => x i k * x i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [(hx i).2]

private theorem contCorr (n : ℕ) : ContinuousOn (@corr n) (region n) := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  unfold corr
  exact ContinuousOn.div (by fun_prop) (by unfold energy; fun_prop)
    (fun x hx => mul_ne_zero (Real.sqrt_pos.2 (hx i).1).ne' (Real.sqrt_pos.2 (hx j).1).ne')

theorem OMA.solution : type_of% @OMA.S_mo_83084_c2.main := by
  classical
  intro n μ inst
  let a : Correlation n := ⟨(1 : Matrix (Fin n) (Fin n) ℝ), by
    constructor
    · exact Matrix.PosSemidef.one
    · intro i; simp⟩
  obtain ⟨y, hy, _⟩ := ontoCorr a
  have ho := regionOpen n
  have hp := ho.measure_pos μ ⟨y, hy⟩
  let g := (region n).piecewise (@corr n) (fun _ => a.val)
  have hg (x : Rows n) : (Matrix.of (g x)).PosSemidef ∧ ∀ i, g x i i = 1 := by
    by_cases hx : x ∈ region n
    · simpa [g, hx] using valid x hx
    · simpa [g, hx] using a.property
  let f : Rows n → Correlation n := fun x => ⟨g x, hg x⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    exact Measurable.piecewise ho.measurableSet (by unfold corr energy; fun_prop) measurable_const
  have he (x) (hx : x ∈ region n) : (f x).val = corr x := by simp [f, g, hx]
  let ρ := (μ (region n))⁻¹ • μ.restrict (region n)
  have : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ, Measure.smul_apply, ENNReal.inv_mul_cancel hp.ne' (finiteRegion μ)]
  refine ⟨f, ρ.map f, hf, he, rfl, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_⟩
  intro U hU hne
  obtain ⟨b, hb⟩ := hne
  obtain ⟨x, hx, hxb⟩ := ontoCorr b
  have hfx : f x = b := Subtype.ext ((he x hx).trans hxb)
  have hopen : IsOpen (region n ∩ f ⁻¹' U) := by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have eq : region n ∩ f ⁻¹' (Subtype.val ⁻¹' V) = region n ∩ corr ⁻¹' V := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_right fun hz => by rw [he z hz]
    rw [eq]
    exact (contCorr n).isOpen_inter_preimage ho hV
  rw [Measure.map_apply hf hU.measurableSet, Measure.smul_apply,
    Measure.restrict_apply (hf hU.measurableSet), Set.inter_comm, smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (finiteRegion μ),
    (hopen.measure_pos μ ⟨x, hx, show f x ∈ U from hfx.symm ▸ hb⟩)⟩
