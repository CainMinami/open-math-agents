import OMAStatements.S_mo_510446_c2

namespace OMA510446

open MeasureTheory Matrix Set Filter Topology
open scoped Real ENNReal NNReal BigOperators Matrix

/-! ### Section 1: Deterministic eigenvalues of `S S^†` for `U ∈ U(3)` -/

private lemma unitary3_row_eq {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    U i 0 * star (U j 0) + U i 1 * star (U j 1) + U i 2 * star (U j 2) =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff.mp hU)) i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, star_eq_conjTranspose,
    Matrix.conjTranspose_apply, add_assoc] using h

private lemma unitary3_col_eq {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    star (U 0 i) * U 0 j + star (U 1 i) * U 1 j + star (U 2 i) * U 2 j =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff'.mp hU)) i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, star_eq_conjTranspose,
    Matrix.conjTranspose_apply, add_assoc] using h

private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma unitary3_col2_normSq {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖U 0 2‖ ^ 2 + ‖U 1 2‖ ^ 2 + ‖U 2 2‖ ^ 2 = 1 := by
  have h := unitary3_col_eq hU 2 2
  have h' : ((‖U 0 2‖ ^ 2 + ‖U 1 2‖ ^ 2 + ‖U 2 2‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_add, Complex.ofReal_add,
      norm_sq_eq_mul_star, norm_sq_eq_mul_star, norm_sq_eq_mul_star]
    simpa [mul_comm] using h
  exact_mod_cast h'

private lemma trunc_mul_conjT_apply {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 2) :
    (OMA.S_mo_510446_c2.trunc U * (OMA.S_mo_510446_c2.trunc U).conjTranspose) i j =
      (if i = j then 1 else 0) - U (Fin.castSucc i) 2 * star (U (Fin.castSucc j) 2) := by
  have h := unitary3_row_eq hU (Fin.castSucc i) (Fin.castSucc j)
  have hij : (Fin.castSucc i = Fin.castSucc j) ↔ i = j := Fin.castSucc_inj
  simp only [hij] at h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_mo_510446_c2.trunc,
    Matrix.conjTranspose_apply]
  change U (Fin.castSucc i) 0 * star (U (Fin.castSucc j) 0) +
      U (Fin.castSucc i) 1 * star (U (Fin.castSucc j) 1) = _
  linear_combination h

private lemma det_part :
    ∀ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (OMA.S_mo_510446_c2.trunc U * (OMA.S_mo_510446_c2.trunc U).conjTranspose).mulVec v = v) ∧
      (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        (OMA.S_mo_510446_c2.trunc U * (OMA.S_mo_510446_c2.trunc U).conjTranspose).mulVec w =
          ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) • w) ∧
      (OMA.S_mo_510446_c2.trunc U * (OMA.S_mo_510446_c2.trunc U).conjTranspose).trace =
        1 + ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) ∧
      (OMA.S_mo_510446_c2.trunc U * (OMA.S_mo_510446_c2.trunc U).conjTranspose).det =
        ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) := by
  intro U hU
  set S := OMA.S_mo_510446_c2.trunc U
  have hcol : U 0 2 * star (U 0 2) + U 1 2 * star (U 1 2) + U 2 2 * star (U 2 2) = 1 := by
    have := unitary3_col_eq hU 2 2
    simpa [mul_comm] using this
  have hn2 : ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) = U 2 2 * star (U 2 2) := norm_sq_eq_mul_star _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hu : U 0 2 = 0 ∧ U 1 2 = 0
    · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, trunc_mul_conjT_apply hU, S, hu.1, hu.2]
    · refine ⟨![-star (U 1 2), star (U 0 2)], ?_, ?_⟩
      · intro h
        apply hu
        refine ⟨?_, ?_⟩
        · have := congrFun h 1; simp at this; exact this
        · have := congrFun h 0; simp at this; exact this
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, trunc_mul_conjT_apply hU, S] <;> ring
  · by_cases hu : U 0 2 = 0 ∧ U 1 2 = 0
    · have hw1 : ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [hn2]; linear_combination hcol - hu.1 * star (U 0 2) - hu.2 * star (U 1 2)
      refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, trunc_mul_conjT_apply hU, S, hu.1, hu.2, hw1]
    · refine ⟨![U 0 2, U 1 2], ?_, ?_⟩
      · intro h
        apply hu
        exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      · ext i; fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, trunc_mul_conjT_apply hU, S, hn2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
            Fin.zero_eta, Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte, Fin.reduceEq]
          linear_combination -U 0 2 * hcol
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, trunc_mul_conjT_apply hU, S, hn2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
            Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte, Fin.reduceEq]
          linear_combination -U 1 2 * hcol
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, trunc_mul_conjT_apply hU, S, hn2,
      Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte]
    linear_combination -hcol
  · simp only [Matrix.det_fin_two, trunc_mul_conjT_apply hU, S, hn2,
      Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte, Fin.reduceEq]
    linear_combination -hcol

/-! ### Section 2: Compact group `U(3)` and normalized Haar measure -/

private abbrev U3 := Matrix.unitaryGroup (Fin 3) ℂ

private lemma isCompact_unitaryGroup3 :
    IsCompact (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
        {U | U * star U = 1} := by
      ext U; exact Matrix.mem_unitaryGroup_iff
    rw [heq]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  let K : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Metric.closedBall (0 : ℂ) 1))
  have hK : IsCompact K :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) 1))
  refine hK.of_isClosed_subset hclosed (fun U hU i _ j _ => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrow : ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 = 1 := by
    have h := unitary3_row_eq hU i i
    have h' : ((‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, Complex.ofReal_add,
        norm_sq_eq_mul_star, norm_sq_eq_mul_star, norm_sq_eq_mul_star]
      simpa using h
    exact_mod_cast h'
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ‖U i 0‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖U i 1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖U i 2‖ ^ 2 := sq_nonneg _
    fin_cases j
    · change ‖U i 0‖ ^ 2 ≤ 1; linarith
    · change ‖U i 1‖ ^ 2 ≤ 1; linarith
    · change ‖U i 2‖ ^ 2 ≤ 1; linarith
  nlinarith [norm_nonneg (U i j)]

private instance instCompactSpaceU3 : CompactSpace U3 :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup3

private instance instSecondCountableU3 : SecondCountableTopology U3 := by
  let _ : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private instance instIsTopologicalGroupU3 : IsTopologicalGroup U3 where
  continuous_mul := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr (continuous_star.comp continuous_subtype_val)

private lemma haar_exists_and_right_inv :
    letI : MeasurableSpace U3 := borel U3
    (∃ μ : Measure U3, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant) ∧
    (∀ μ : Measure U3, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      ∀ g : U3, μ.map (· * g) = μ) := by
  let _ : MeasurableSpace U3 := borel U3
  have _ : BorelSpace U3 := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts U3 := ⊤
  refine ⟨⟨Measure.haarMeasure K₀, ?_, inferInstance⟩, ?_⟩
  · constructor
    have h : (K₀ : Set U3) = Set.univ := rfl
    rw [← h]
    exact Measure.haarMeasure_self
  · intro μ hprob hleft g
    let ν := μ.map (· * g)
    have hmeas : Measurable (· * g : U3 → U3) := (continuous_mul_const g).measurable
    have hprobν : IsProbabilityMeasure ν :=
      Measure.isProbabilityMeasure_map hmeas.aemeasurable
    have hleftν : ν.IsMulLeftInvariant := by
      constructor
      intro h
      rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
      have hcomp : ((h * ·) ∘ (· * g) : U3 → U3) = (· * g) ∘ (h * ·) := by
        ext x; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul h).measurable,
        hleft.map_mul_left_eq_self h]
    have hμK : μ K₀ = 1 := by
      change μ Set.univ = 1; exact measure_univ
    have hνK : ν K₀ = 1 := by
      change ν Set.univ = 1; exact measure_univ
    have h1 : μ = Measure.haarMeasure K₀ := by
      rw [Measure.haarMeasure_unique μ K₀, hμK, one_smul]
    have h2 : ν = Measure.haarMeasure K₀ := by
      rw [Measure.haarMeasure_unique ν K₀, hνK, one_smul]
    exact h2.trans h1.symm

/-! ### Section 3: Takagi factorization of symmetric `U ∈ U(3)` -/

private lemma exists_common_unit_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hpos : 0 < Module.finrank ℝ E)
    {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hcomm : A.comp B = B.comp A) :
    ∃ (u : E) (a b : ℝ), ‖u‖ = 1 ∧ A u = a • u ∧ B u = b • u := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  let eA := hA.eigenvectorBasis rfl
  let a : ℝ := hA.eigenvalues rfl ⟨0, hpos⟩
  let V : Submodule ℝ E := LinearMap.ker (A - a • LinearMap.id)
  have hVne : ∃ v ∈ V, v ≠ 0 := by
    refine ⟨eA ⟨0, hpos⟩, ?_, (eA.orthonormal.ne_zero _)⟩
    simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact hA.apply_eigenvectorBasis rfl ⟨0, hpos⟩
  have hBV : ∀ v ∈ V, B v ∈ V := by
    intro v hv
    simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hv ⊢
    have h := congrArg (fun f : E →ₗ[ℝ] E => f v) hcomm
    simp only [LinearMap.comp_apply] at h
    rw [h, hv, map_smul]
  let BV : V →ₗ[ℝ] V := B.restrict hBV
  have hBVsym : BV.IsSymmetric := by
    intro x y
    exact hB x.1 y.1
  have hVpos : 0 < Module.finrank ℝ V := by
    obtain ⟨v, hv, hvn⟩ := hVne
    haveI : Nontrivial V := ⟨⟨⟨v, hv⟩, 0, fun h => hvn (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  let eB := hBVsym.eigenvectorBasis rfl
  let uV : V := eB ⟨0, hVpos⟩
  refine ⟨uV.1, a, hBVsym.eigenvalues rfl ⟨0, hVpos⟩, ?_, ?_, ?_⟩
  · change ‖uV‖ = 1
    exact eB.orthonormal.1 ⟨0, hVpos⟩
  · have hu : uV.1 ∈ V := uV.2
    have hm : (A - a • (LinearMap.id : E →ₗ[ℝ] E)) uV.1 = 0 := LinearMap.mem_ker.mp hu
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hm
    exact sub_eq_zero.mp hm
  · have h := congrArg Subtype.val (hBVsym.apply_eigenvectorBasis rfl ⟨0, hVpos⟩)
    exact h

private lemma exists_common_orthonormal_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (n : ℕ), Module.finrank ℝ E = n →
    ∀ {A B : E →ₗ[ℝ] E}, A.IsSymmetric → B.IsSymmetric → A.comp B = B.comp A →
    ∃ (u : Fin n → E) (a b : Fin n → ℝ),
      Orthonormal ℝ u ∧ (∀ i, A (u i) = a i • u i) ∧ (∀ i, B (u i) = b i • u i) := by
  intro n
  induction n generalizing E with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, orthonormal_iff_ite.mpr (fun i => i.elim0),
      fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hn A B hA hB hcomm
    obtain ⟨u0, a0, b0, hu0, hAu0, hBu0⟩ :=
      exists_common_unit_eigenvector (by omega : 0 < Module.finrank ℝ E) hA hB hcomm
    let W : Submodule ℝ E := (ℝ ∙ u0)ᗮ
    have hAW : ∀ w ∈ W, A w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      rw [hA w u0, hAu0, inner_smul_right, hw, mul_zero]
    have hBW : ∀ w ∈ W, B w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      rw [hB w u0, hBu0, inner_smul_right, hw, mul_zero]
    have hfinW : Module.finrank ℝ W = k := by
      have hspan : Module.finrank ℝ (ℝ ∙ u0) = 1 :=
        finrank_span_singleton (fun h => by simp [h] at hu0)
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u0)
      change Module.finrank ℝ (ℝ ∙ u0) + Module.finrank ℝ W = Module.finrank ℝ E at hsum
      omega
    have hcommW : (A.restrict hAW).comp (B.restrict hBW) =
        (B.restrict hBW).comp (A.restrict hAW) := by
      ext ⟨w, hw⟩
      exact congrArg (fun f : E →ₗ[ℝ] E => f w) hcomm
    obtain ⟨uw, aw, bw, huw, hAuw, hBuw⟩ :=
      ih hfinW (fun x y => hA x.1 y.1) (fun x y => hB x.1 y.1) hcommW
    refine ⟨Fin.cons u0 (fun i => (uw i).1), Fin.cons a0 aw, Fin.cons b0 bw, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hu0]
      · simp only [Fin.cons_zero, Fin.cons_succ, Fin.ne_of_lt (Fin.succ_pos j'), ↓reduceIte]
        have h : inner ℝ u0 (uw j').1 = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (uw j').2
        exact h
      · simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (uw i').2
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp huw i' j'
    · intro i; refine Fin.cases hAu0 (fun i' => ?_) i
      exact congrArg Subtype.val (hAuw i')
    · intro i; refine Fin.cases hBu0 (fun i' => ?_) i
      exact congrArg Subtype.val (hBuw i')

private lemma takagi3 {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hsym : U.IsSymm) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 3) ℂ, U = V * V.transpose := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (U i j).re
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (U i j).im
  have hAsym : A.IsSymm := by
    ext i j; have h := congrFun (congrFun hsym i) j
    exact congrArg Complex.re h
  have hBsym : B.IsSymm := by
    ext i j; have h := congrFun (congrFun hsym i) j
    exact congrArg Complex.im h
  have hUeq : ∀ i j, U i j = (A i j : ℂ) + Complex.I * (B i j : ℂ) := fun i j => by
    apply Complex.ext <;> simp [A, B]
  have hAB_sum : A * A + B * B = 1 := by
    ext i j
    have h := unitary3_row_eq hU i j
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at hre ⊢
    have hi : ∀ k, A k j = A j k := fun k => congrFun (congrFun hAsym j) k
    have hj : ∀ k, B k j = B j k := fun k => congrFun (congrFun hBsym j) k
    simp only [hi, hj]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Complex.one_re] at hre ⊢; dsimp only [A, B] at *; linarith
    · simp only [hij, ↓reduceIte, Complex.zero_re] at hre ⊢; dsimp only [A, B] at *; linarith
  have hAB_comm : A * B = B * A := by
    ext i j
    have h := unitary3_row_eq hU i j
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at him ⊢
    have hi : ∀ k, A k j = A j k := fun k => congrFun (congrFun hAsym j) k
    have hj : ∀ k, B k j = B j k := fun k => congrFun (congrFun hBsym j) k
    simp only [hi, hj]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Complex.one_im] at him ⊢; dsimp only [A, B] at *; linarith
    · simp only [hij, ↓reduceIte, Complex.zero_im] at him ⊢; dsimp only [A, B] at *; linarith
  let TA : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
      ((Matrix.mulVecLin A).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)
  let TB : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
      ((Matrix.mulVecLin B).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)
  have hTA_sym : TA.IsSymmetric := by
    intro x y
    change ∑ i : Fin 3, y.ofLp i * (∑ j : Fin 3, A i j * x.ofLp j) =
           ∑ i : Fin 3, (∑ j : Fin 3, A i j * y.ofLp j) * x.ofLp i
    simp only [Fin.sum_univ_three]
    have h1 : A 0 1 = A 1 0 := congrFun (congrFun hAsym 1) 0
    have h2 : A 0 2 = A 2 0 := congrFun (congrFun hAsym 2) 0
    have h3 : A 1 2 = A 2 1 := congrFun (congrFun hAsym 2) 1
    rw [h1, h2, h3]; ring
  have hTB_sym : TB.IsSymmetric := by
    intro x y
    change ∑ i : Fin 3, y.ofLp i * (∑ j : Fin 3, B i j * x.ofLp j) =
           ∑ i : Fin 3, (∑ j : Fin 3, B i j * y.ofLp j) * x.ofLp i
    simp only [Fin.sum_univ_three]
    have h1 : B 0 1 = B 1 0 := congrFun (congrFun hBsym 1) 0
    have h2 : B 0 2 = B 2 0 := congrFun (congrFun hBsym 2) 0
    have h3 : B 1 2 = B 2 1 := congrFun (congrFun hBsym 2) 1
    rw [h1, h2, h3]; ring
  have hTcomm : TA.comp TB = TB.comp TA := by
    ext x i
    show (A.mulVec (B.mulVec x.ofLp)) i = (B.mulVec (A.mulVec x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB_comm]
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨u, a, b, hu, hAu, hBu⟩ :=
    exists_common_orthonormal_basis 3 hfin3 hTA_sym hTB_sym hTcomm
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => u k i
  have hQtQ : Q.transpose * Q = 1 := by
    ext j k
    have h := orthonormal_iff_ite.mp hu j k
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
    show ∑ i : Fin 3, u j i * u k i = if j = k then 1 else 0
    simpa [mul_comm] using h
  have hQQt : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQtQ
  have hAQ : A * Q = Q * Matrix.diagonal a := by
    ext i k
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp i) (hAu k)
    change (∑ x : Fin 3, A i x * (u k).ofLp x) = a k * (u k).ofLp i at h
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q]
    rw [h, mul_comm]
  have hBQ : B * Q = Q * Matrix.diagonal b := by
    ext i k
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp i) (hBu k)
    change (∑ x : Fin 3, B i x * (u k).ofLp x) = b k * (u k).ofLp i at h
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q]
    rw [h, mul_comm]
  have hab : ∀ k : Fin 3, a k ^ 2 + b k ^ 2 = 1 := by
    intro k
    have h1 := congrFun (congrFun hAB_sum 0) 0
    have h2 : (Q.transpose * (A * A + B * B) * Q) k k = 1 := by
      rw [hAB_sum, Matrix.mul_one, hQtQ]; simp
    have hAA : Q.transpose * (A * A) * Q = Matrix.diagonal (fun j => a j ^ 2) := by
      calc Q.transpose * (A * A) * Q = Q.transpose * (A * (A * Q)) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * (A * (Q * Matrix.diagonal a)) := by rw [hAQ]
        _ = Q.transpose * ((A * Q) * Matrix.diagonal a) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * (Q * Matrix.diagonal a * Matrix.diagonal a) := by rw [hAQ]
        _ = (Q.transpose * Q) * (Matrix.diagonal a * Matrix.diagonal a) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => a j ^ 2) := by
          rw [hQtQ, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 1; ext j; ring
    have hBB : Q.transpose * (B * B) * Q = Matrix.diagonal (fun j => b j ^ 2) := by
      calc Q.transpose * (B * B) * Q = Q.transpose * (B * (B * Q)) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * (B * (Q * Matrix.diagonal b)) := by rw [hBQ]
        _ = Q.transpose * ((B * Q) * Matrix.diagonal b) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * (Q * Matrix.diagonal b * Matrix.diagonal b) := by rw [hBQ]
        _ = (Q.transpose * Q) * (Matrix.diagonal b * Matrix.diagonal b) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => b j ^ 2) := by
          rw [hQtQ, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 1; ext j; ring
    have h3 : Q.transpose * (A * A + B * B) * Q =
        Matrix.diagonal (fun j => a j ^ 2 + b j ^ 2) := by
      rw [Matrix.mul_add, Matrix.add_mul, hAA, hBB]
      ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
    rw [h3] at h2
    simpa [Matrix.diagonal_apply] using h2
  let c : Fin 3 → ℂ := fun k => (a k : ℂ) + Complex.I * (b k : ℂ)
  have hcnorm : ∀ k, ‖c k‖ = 1 := by
    intro k
    have hns : Complex.normSq (c k) = 1 := by
      simp [c, Complex.normSq_apply]; linarith [hab k]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simpa [Complex.normSq_apply, sq] using congrArg Real.sqrt hns
  let z : Fin 3 → ℂ := fun k => Complex.exp (Complex.I * ((Complex.arg (c k) / 2 : ℝ) : ℂ))
  have hz_norm : ∀ k, z k * star (z k) = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [z, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : Complex.I * ((Complex.arg (c k) / 2 : ℝ) : ℂ) +
        -Complex.I * ((Complex.arg (c k) / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hz_sq : ∀ k, z k * z k = c k := by
    intro k
    rw [← Complex.exp_add]
    have hadd : Complex.I * ((Complex.arg (c k) / 2 : ℝ) : ℂ) +
        Complex.I * ((Complex.arg (c k) / 2 : ℝ) : ℂ) =
        ((Complex.arg (c k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hadd]
    have := Complex.norm_mul_exp_arg_mul_I (c k)
    rw [hcnorm k, Complex.ofReal_one, one_mul] at this
    exact this
  let QC : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => (Q i k : ℂ)
  let V : Matrix (Fin 3) (Fin 3) ℂ := QC * Matrix.diagonal z
  refine ⟨V, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hstarQ : star QC = QC.transpose := by
      ext i j; simp [QC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.transpose_apply]
    have hQQtC : QC * QC.transpose = 1 := by
      ext i j
      have h := congrFun (congrFun hQQt i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, QC] at h ⊢
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) h
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hc
      have hif : Complex.ofReal (if i = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        split_ifs <;> simp
      rw [hif] at hc
      exact hc
    calc V * star V = QC * (Matrix.diagonal z * star (Matrix.diagonal z)) * star QC := by
          simp [V, star_mul, Matrix.mul_assoc]
      _ = QC * 1 * QC.transpose := by
          rw [hstarQ]; congr 2
          ext i j
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
          by_cases hij : i = j
          · subst hij; simpa [Complex.star_def] using hz_norm i
          · simp [hij, Ne.symm hij]
      _ = 1 := by rw [Matrix.mul_one, hQQtC]
  · have hA_eq : A = Q * Matrix.diagonal a * Q.transpose := by
      calc A = A * (Q * Q.transpose) := by rw [hQQt, Matrix.mul_one]
        _ = (A * Q) * Q.transpose := by simp [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal a * Q.transpose := by rw [hAQ]
    have hB_eq : B = Q * Matrix.diagonal b * Q.transpose := by
      calc B = B * (Q * Q.transpose) := by rw [hQQt, Matrix.mul_one]
        _ = (B * Q) * Q.transpose := by simp [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal b * Q.transpose := by rw [hBQ]
    have hVVT : V * V.transpose = QC * Matrix.diagonal c * QC.transpose := by
      calc V * V.transpose = QC * Matrix.diagonal z * (Matrix.diagonal z * QC.transpose) := by
            rw [show V = QC * Matrix.diagonal z from rfl, Matrix.transpose_mul,
              Matrix.diagonal_transpose]
        _ = QC * (Matrix.diagonal z * Matrix.diagonal z) * QC.transpose := by
            simp only [Matrix.mul_assoc]
        _ = QC * Matrix.diagonal c * QC.transpose := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : Matrix.diagonal (fun k => z k * z k) = Matrix.diagonal c := by
              congr 1; ext k; exact hz_sq k
            rw [hdiag]
    rw [hVVT]
    ext i j
    rw [hUeq i j, hA_eq, hB_eq]
    simp [QC, c, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring

/-! ### Section 4: Parametrization `symVec`, Euclidean embedding, and `det G = 8` -/

private noncomputable def symVec (x : Fin 6 → ℝ) : Fin 6 → ℂ :=
  let lam := x 0; let t := x 1; let p1 := x 2; let p2 := x 3; let p3 := x 4; let d := x 5
  let r : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
  let rl : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
  let ct : ℂ := ((Real.sqrt t : ℝ) : ℂ)
  let st : ℂ := ((Real.sqrt (1 - t) : ℝ) : ℂ)
  let e1 := Complex.exp (Complex.I * (p1 : ℂ))
  let e2 := Complex.exp (Complex.I * (p2 : ℂ))
  let e3 := Complex.exp (Complex.I * (p3 : ℂ))
  let e3c := Complex.exp (-Complex.I * (p3 : ℂ))
  let ed := Complex.exp (Complex.I * (d : ℂ))
  ![e1 ^ 2 * e3c * (ed * ((1 - t : ℝ) : ℂ) - rl * (t : ℂ)),
    e1 * e2 * e3c * (-(ed + rl) * ct * st),
    e2 ^ 2 * e3c * (ed * (t : ℂ) - rl * ((1 - t : ℝ) : ℂ)),
    r * ct * e1,
    r * st * e2,
    rl * e3]

private def toMat (z : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![z 0, z 1, z 3], ![z 1, z 2, z 4], ![z 3, z 4, z 5]]

private def fromMat (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 6 → ℂ :=
  ![M 0 0, M 0 1, M 1 1, M 0 2, M 1 2, M 2 2]

private lemma toMat_isSymm (z : Fin 6 → ℂ) : (toMat z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma fromMat_toMat (z : Fin 6 → ℂ) : fromMat (toMat z) = z := by
  ext i; fin_cases i <;> rfl

private lemma toMat_fromMat {M : Matrix (Fin 3) (Fin 3) ℂ} (h : M.IsSymm) :
    toMat (fromMat M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 2) 0
  · exact congrFun (congrFun h 2) 1

private lemma cexp_mul_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [this, Complex.exp_zero]

private lemma star_cexp_I (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

private lemma star_cexp_negI (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

private def Ω : Set (Fin 6 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 ∧
       -Real.pi < x 2 ∧ x 2 < Real.pi ∧
       -Real.pi < x 3 ∧ x 3 < Real.pi ∧
       -Real.pi < x 4 ∧ x 4 < Real.pi ∧
       -Real.pi < x 5 ∧ x 5 < Real.pi}

private lemma isOpen_Ω : IsOpen Ω := by
  have hc : ∀ i : Fin 6, Continuous (fun x : Fin 6 → ℝ => x i) := continuous_apply
  have h1 : ∀ (i : Fin 6) (a b : ℝ), IsOpen {x : Fin 6 → ℝ | a < x i ∧ x i < b} :=
    fun i a b => (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)
  have heq : Ω = {x | 0 < x 0 ∧ x 0 < 1} ∩ ({x | 0 < x 1 ∧ x 1 < 1} ∩
      ({x | -Real.pi < x 2 ∧ x 2 < Real.pi} ∩ ({x | -Real.pi < x 3 ∧ x 3 < Real.pi} ∩
      ({x | -Real.pi < x 4 ∧ x 4 < Real.pi} ∩ {x | -Real.pi < x 5 ∧ x 5 < Real.pi})))) := by
    ext x; simp [Ω, and_assoc]
  rw [heq]
  exact (h1 0 _ _).inter ((h1 1 _ _).inter ((h1 2 _ _).inter ((h1 3 _ _).inter
    ((h1 4 _ _).inter (h1 5 _ _)))))

private lemma symVec_mem_unitary {x : Fin 6 → ℝ}
    (h0l : 0 ≤ x 0) (h0r : x 0 ≤ 1) (h1l : 0 ≤ x 1) (h1r : x 1 ≤ 1) :
    toMat (symVec x) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set r : ℂ := ((Real.sqrt (1 - x 0) : ℝ) : ℂ)
  set rl : ℂ := ((Real.sqrt (x 0) : ℝ) : ℂ)
  set ct : ℂ := ((Real.sqrt (x 1) : ℝ) : ℂ)
  set st : ℂ := ((Real.sqrt (1 - x 1) : ℝ) : ℂ)
  set t : ℂ := (x 1 : ℂ)
  set tc : ℂ := ((1 - x 1 : ℝ) : ℂ)
  set e1 := Complex.exp (Complex.I * (x 2 : ℂ))
  set e1c := Complex.exp (-Complex.I * (x 2 : ℂ))
  set e2 := Complex.exp (Complex.I * (x 3 : ℂ))
  set e2c := Complex.exp (-Complex.I * (x 3 : ℂ))
  set e3 := Complex.exp (Complex.I * (x 4 : ℂ))
  set e3c := Complex.exp (-Complex.I * (x 4 : ℂ))
  set ed := Complex.exp (Complex.I * (x 5 : ℂ))
  set edc := Complex.exp (-Complex.I * (x 5 : ℂ))
  have hrl2 : rl ^ 2 = (x 0 : ℂ) := by
    rw [show rl = ((Real.sqrt (x 0) : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt h0l]
  have hr2 : r ^ 2 = ((1 - x 0 : ℝ) : ℂ) := by
    rw [show r = ((Real.sqrt (1 - x 0) : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
  have hct2 : ct ^ 2 = t := by
    rw [show ct = ((Real.sqrt (x 1) : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt h1l]
  have hst2 : st ^ 2 = tc := by
    rw [show st = ((Real.sqrt (1 - x 1) : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
  have h1 : e1 * e1c = 1 := cexp_mul_neg (x 2)
  have h2 : e2 * e2c = 1 := cexp_mul_neg (x 3)
  have h3 : e3 * e3c = 1 := cexp_mul_neg (x 4)
  have hd : ed * edc = 1 := cexp_mul_neg (x 5)
  have hsum_t : t + tc = 1 := by simp [t, tc]
  have hsum_l : r ^ 2 + rl ^ 2 = 1 := by rw [hr2, hrl2]; push_cast; ring
  have h1s : star e1 = e1c := star_cexp_I (x 2)
  have h2s : star e2 = e2c := star_cexp_I (x 3)
  have h3s : star e3 = e3c := star_cexp_I (x 4)
  have h3cs : star e3c = e3 := star_cexp_negI (x 4)
  have hds : star ed = edc := star_cexp_I (x 5)
  have hrs : star r = r := by simp [r, Complex.star_def]
  have hrls : star rl = rl := by simp [rl, Complex.star_def]
  have hcts : star ct = ct := by simp [ct, Complex.star_def]
  have hsts : star st = st := by simp [st, Complex.star_def]
  have hts : star t = t := by simp [t, Complex.star_def]
  have htcs : star tc = tc := by simp [tc, Complex.star_def]
  have h1s' : starRingEnd ℂ e1 = e1c := by rw [← Complex.star_def]; exact h1s
  have h2s' : starRingEnd ℂ e2 = e2c := by rw [← Complex.star_def]; exact h2s
  have h3s' : starRingEnd ℂ e3 = e3c := by rw [← Complex.star_def]; exact h3s
  have hds' : starRingEnd ℂ ed = edc := by rw [← Complex.star_def]; exact hds
  have hrs' : starRingEnd ℂ r = r := by rw [← Complex.star_def]; exact hrs
  have hrls' : starRingEnd ℂ rl = rl := by rw [← Complex.star_def]; exact hrls
  have hcts' : starRingEnd ℂ ct = ct := by rw [← Complex.star_def]; exact hcts
  have hsts' : starRingEnd ℂ st = st := by rw [← Complex.star_def]; exact hsts
  have hcs_r : ct ^ 2 + st ^ 2 = 1 := by rw [hct2, hst2]; exact hsum_t
  have hD : (Matrix.diagonal ![e1, e2, e3]) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, h1s', h1]
    | 1, 1 => simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, h2s', h2]
    | 2, 2 => simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, h3s', h3]
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hR : (Matrix.of ![![ct, -st, 0], ![st, ct, 0], ![0, 0, 1]]) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; match i, j with
    | 0, 0 | 1, 1 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, hcts', hsts']
      linear_combination hcs_r
    | 2, 2 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, hcts', hsts']
      try ring
  have hM0 : (Matrix.of ![![-rl, 0, r], ![0, ed, 0], ![r, 0, rl]]) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; match i, j with
    | 0, 0 | 2, 2 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, hrs', hrls']
      linear_combination hsum_l
    | 1, 1 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, hds', hd]
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three, hrs', hrls']
      try ring
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![e1, e2, e3]
  let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![ct, -st, 0], ![st, ct, 0], ![0, 0, 1]]
  let M0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![-rl, 0, r], ![0, ed, 0], ![r, 0, rl]]
  have hfac : toMat (symVec x) = e3c • (D * R * M0 * R.transpose * D) := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [toMat, Matrix.of_apply, symVec, D, R, M0, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        show Complex.exp (Complex.I * (x 2 : ℂ)) = e1 from rfl,
        show Complex.exp (Complex.I * (x 3 : ℂ)) = e2 from rfl,
        show Complex.exp (Complex.I * (x 4 : ℂ)) = e3 from rfl,
        show Complex.exp (-Complex.I * (x 4 : ℂ)) = e3c from rfl,
        show Complex.exp (Complex.I * (x 5 : ℂ)) = ed from rfl,
        show ((Real.sqrt (1 - x 0) : ℝ) : ℂ) = r from rfl,
        show ((Real.sqrt (x 0) : ℝ) : ℂ) = rl from rfl,
        show ((Real.sqrt (x 1) : ℝ) : ℂ) = ct from rfl,
        show ((Real.sqrt (1 - x 1) : ℝ) : ℂ) = st from rfl,
        show (x 1 : ℂ) = ct ^ 2 from hct2.symm,
        show ((1 - x 1 : ℝ) : ℂ) = st ^ 2 from hst2.symm]
      ring
    | 0, 2 | 2, 0 =>
      simp only [toMat, Matrix.of_apply, symVec, D, R, M0, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        show Complex.exp (Complex.I * (x 2 : ℂ)) = e1 from rfl,
        show Complex.exp (Complex.I * (x 4 : ℂ)) = e3 from rfl,
        show Complex.exp (-Complex.I * (x 4 : ℂ)) = e3c from rfl,
        show ((Real.sqrt (1 - x 0) : ℝ) : ℂ) = r from rfl,
        show ((Real.sqrt (x 1) : ℝ) : ℂ) = ct from rfl]
      linear_combination -(r * ct * e1) * h3
    | 1, 2 | 2, 1 =>
      simp only [toMat, Matrix.of_apply, symVec, D, R, M0, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        show Complex.exp (Complex.I * (x 3 : ℂ)) = e2 from rfl,
        show Complex.exp (Complex.I * (x 4 : ℂ)) = e3 from rfl,
        show Complex.exp (-Complex.I * (x 4 : ℂ)) = e3c from rfl,
        show ((Real.sqrt (1 - x 0) : ℝ) : ℂ) = r from rfl,
        show ((Real.sqrt (1 - x 1) : ℝ) : ℂ) = st from rfl]
      linear_combination -(r * st * e2) * h3
    | 2, 2 =>
      simp only [toMat, Matrix.of_apply, symVec, D, R, M0, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        show Complex.exp (Complex.I * (x 4 : ℂ)) = e3 from rfl,
        show Complex.exp (-Complex.I * (x 4 : ℂ)) = e3c from rfl,
        show ((Real.sqrt (x 0) : ℝ) : ℂ) = rl from rfl]
      linear_combination -(rl * e3) * h3
  rw [hfac]
  have hprod : D * R * M0 * R.transpose * D ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hD hR) hM0)
      (Matrix.transpose_mem_unitaryGroup_iff.mpr hR)) hD
  rw [star_smul, h3cs, smul_mul_smul_comm, show e3c * e3 = 1 by rw [mul_comm]; exact h3, one_smul]
  exact Matrix.mem_unitaryGroup_iff.mp hprod

private lemma symVec_periodic (x : Fin 6 → ℝ) (k : Fin 4) :
    symVec (Function.update x ⟨k.1 + 2, by omega⟩ (x ⟨k.1 + 2, by omega⟩ + 2 * Real.pi)) =
      symVec x := by
  have hexp : ∀ θ : ℝ, Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := fun θ => by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexpn : ∀ θ : ℝ, Complex.exp (-Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := fun θ => by
    rw [show -Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (θ : ℂ) - (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  fin_cases k
  · change symVec (Function.update x 2 (x 2 + 2 * Real.pi)) = symVec x
    ext i; fin_cases i <;>
      simp only [symVec, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, hexp]
  · change symVec (Function.update x 3 (x 3 + 2 * Real.pi)) = symVec x
    ext i; fin_cases i <;>
      simp only [symVec, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 6) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
        Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3),
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, hexp]
  · change symVec (Function.update x 4 (x 4 + 2 * Real.pi)) = symVec x
    ext i; fin_cases i <;>
      simp only [symVec, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 6) ≠ 4),
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 4),
        Function.update_of_ne (by decide : (2 : Fin 6) ≠ 4),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 4),
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 4),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, hexp, hexpn]
  · change symVec (Function.update x 5 (x 5 + 2 * Real.pi)) = symVec x
    ext i; fin_cases i <;>
      simp only [symVec, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, hexp]

private noncomputable def zDelta (z : Fin 6 → ℂ) : ℂ :=
  let lam := ‖z 5‖ ^ 2
  let t := ‖z 3‖ ^ 2 / (1 - lam)
  let p1 := Complex.arg (z 3)
  let p2 := Complex.arg (z 4)
  let p3 := Complex.arg (z 5)
  Neg.neg (z 1 / ((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((p3 - p1 - p2 : ℝ) : ℂ)) + ((Real.sqrt lam : ℝ) : ℂ))

private noncomputable def invU (z : Fin 6 → ℂ) : Fin 6 → ℝ :=
  let lam := ‖z 5‖ ^ 2
  let t := ‖z 3‖ ^ 2 / (1 - lam)
  ![lam, t, Complex.arg (z 3), Complex.arg (z 4), Complex.arg (z 5), Complex.arg (zDelta z)]

private def UGood : Set (Fin 6 → ℂ) :=
  {z | 0 < ‖z 5‖ ^ 2 ∧ ‖z 5‖ ^ 2 < 1 ∧ 0 < ‖z 3‖ ^ 2 ∧ ‖z 3‖ ^ 2 < 1 - ‖z 5‖ ^ 2 ∧
       z 3 ∈ Complex.slitPlane ∧ z 4 ∈ Complex.slitPlane ∧ z 5 ∈ Complex.slitPlane ∧
       zDelta z ∈ Complex.slitPlane}

private lemma norm_mul_cexp_slit {r θ : ℝ} (hr : 0 < r) (hl : -Real.pi < θ) (hu : θ < Real.pi) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ Complex.slitPlane ∧
      Complex.arg ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    rw [show (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = r • Complex.exp (Complex.I * (θ : ℂ)) by
      simp [Complex.real_smul]]
    by_cases hc : 0 < Real.cos θ
    · left
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hr hc
    · right
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hne : θ ≠ 0 := by intro h0; subst h0; simp at hc
      exact mul_ne_zero hr.ne' (fun hs => hne (by
        have := Real.sin_eq_zero_iff.mp hs
        rcases this with ⟨n, hn⟩
        have : n = 0 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [Real.pi_pos]
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
            nlinarith [Real.pi_pos]
        simp [this] at hn; linarith))
  · rw [Complex.arg_real_mul _ hr, mul_comm Complex.I, Complex.arg_exp_mul_I]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith, by linarith⟩

private lemma symVec_mem_UGood {x : Fin 6 → ℝ} (hx : x ∈ Ω) : symVec x ∈ UGood := by
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩ := hx
  have hnu : ‖(symVec x) 3‖ ^ 2 = (1 - x 0) * x 1 := by
    simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - x 0),
      Real.sq_sqrt h1l.le]
  have hnw : ‖(symVec x) 5‖ ^ 2 = x 0 := by
    simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0l.le]
  have hu_sl := norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 0)) (Real.sqrt_pos.mpr h1l)) h2l h2r
  have hv_sl := norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 0)) (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 1))) h3l h3r
  have hw_sl := norm_mul_cexp_slit (Real.sqrt_pos.mpr h0l) h4l h4r
  have hd_sl := norm_mul_cexp_slit zero_lt_one h5l h5r
  have hzd : zDelta (symVec x) = Complex.exp (Complex.I * (x 5 : ℂ)) := by
    have ht : ‖(symVec x) 3‖ ^ 2 / (1 - ‖(symVec x) 5‖ ^ 2) = x 1 := by
      rw [hnu, hnw]; field_simp [show (1 - x 0) ≠ 0 by linarith]
    have hp1 : Complex.arg ((symVec x) 3) = x 2 := by simpa [symVec, Complex.ofReal_mul] using hu_sl.2
    have hp2 : Complex.arg ((symVec x) 4) = x 3 := by simpa [symVec, Complex.ofReal_mul] using hv_sl.2
    have hp3 : Complex.arg ((symVec x) 5) = x 4 := by simpa [symVec] using hw_sl.2
    dsimp only [zDelta]
    rw [ht, hnw, hp1, hp2, hp3]
    simp only [symVec, Real.sqrt_mul h1l.le, Complex.ofReal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    have hcexp_cancel :
        Complex.exp (Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ)) *
        Complex.exp (-(Complex.I * (x 4 : ℂ))) *
        Complex.exp (Complex.I * ((x 4 - x 2 - x 3 : ℝ) : ℂ)) = 1 := by
      simp only [← Complex.exp_add]
      have : Complex.I * (x 2 : ℂ) + Complex.I * (x 3 : ℂ) + -(Complex.I * (x 4 : ℂ)) +
          Complex.I * ((x 4 - x 2 - x 3 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have hne1 : (Real.sqrt (x 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1l).ne'
    have hne2 : (Real.sqrt (1 - x 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 1)).ne'
    field_simp [hne1, hne2]
    linear_combination (Complex.exp (Complex.I * (x 5 : ℂ)) + (Real.sqrt (x 0) : ℂ)) * hcexp_cancel
  refine ⟨by rw [hnw]; exact h0l, by rw [hnw]; exact h0r,
    by rw [hnu]; exact mul_pos (by linarith) h1l,
    by rw [hnu, hnw]; nlinarith,
    by simpa [symVec, Complex.ofReal_mul] using hu_sl.1,
    by simpa [symVec, Complex.ofReal_mul] using hv_sl.1,
    by simpa [symVec] using hw_sl.1,
    by rw [hzd]; simpa using hd_sl.1⟩

private lemma invU_symVec {x : Fin 6 → ℝ} (hx : x ∈ Ω) : invU (symVec x) = x := by
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩ := hx
  have hnu : ‖(symVec x) 3‖ ^ 2 = (1 - x 0) * x 1 := by
    simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - x 0),
      Real.sq_sqrt h1l.le]
  have hnw : ‖(symVec x) 5‖ ^ 2 = x 0 := by
    simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0l.le]
  have hu := (norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 0)) (Real.sqrt_pos.mpr h1l)) h2l h2r).2
  have hv := (norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 0)) (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 1))) h3l h3r).2
  have hw := (norm_mul_cexp_slit (Real.sqrt_pos.mpr h0l) h4l h4r).2
  have hd := (norm_mul_cexp_slit zero_lt_one h5l h5r).2
  have hzd : zDelta (symVec x) = Complex.exp (Complex.I * (x 5 : ℂ)) := by
    have ht : ‖(symVec x) 3‖ ^ 2 / (1 - ‖(symVec x) 5‖ ^ 2) = x 1 := by
      rw [hnu, hnw]; field_simp [show (1 - x 0) ≠ 0 by linarith]
    have hp1 : Complex.arg ((symVec x) 3) = x 2 := by simpa [symVec, Complex.ofReal_mul] using hu
    have hp2 : Complex.arg ((symVec x) 4) = x 3 := by simpa [symVec, Complex.ofReal_mul] using hv
    have hp3 : Complex.arg ((symVec x) 5) = x 4 := by simpa [symVec] using hw
    dsimp only [zDelta]
    rw [ht, hnw, hp1, hp2, hp3]
    simp only [symVec, Real.sqrt_mul h1l.le, Complex.ofReal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    have hcexp_cancel :
        Complex.exp (Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ)) *
        Complex.exp (-(Complex.I * (x 4 : ℂ))) *
        Complex.exp (Complex.I * ((x 4 - x 2 - x 3 : ℝ) : ℂ)) = 1 := by
      simp only [← Complex.exp_add]
      have : Complex.I * (x 2 : ℂ) + Complex.I * (x 3 : ℂ) + -(Complex.I * (x 4 : ℂ)) +
          Complex.I * ((x 4 - x 2 - x 3 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have hne1 : (Real.sqrt (x 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1l).ne'
    have hne2 : (Real.sqrt (1 - x 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - x 1)).ne'
    field_simp [hne1, hne2]
    linear_combination (Complex.exp (Complex.I * (x 5 : ℂ)) + (Real.sqrt (x 0) : ℂ)) * hcexp_cancel
  ext i; fin_cases i
  · simp [invU, hnw]
  · simp [invU, hnu, hnw]; field_simp [show (1 - x 0) ≠ 0 by linarith]
  · simpa [invU, symVec, Complex.ofReal_mul] using hu
  · simpa [invU, symVec, Complex.ofReal_mul] using hv
  · simpa [invU, symVec] using hw
  · simpa [invU, hzd] using hd

private lemma invU_mem_Ω {z : Fin 6 → ℂ} (hz : z ∈ UGood) : invU z ∈ Ω := by
  obtain ⟨h0l, h0r, h1l, h1r, h3s, h4s, h5s, hds⟩ := hz
  have harg : ∀ w ∈ Complex.slitPlane, -Real.pi < Complex.arg w ∧ Complex.arg w < Real.pi := by
    intro w hw
    refine ⟨Complex.neg_pi_lt_arg w, ?_⟩
    exact lt_of_le_of_ne (Complex.arg_le_pi w) (fun h => by
      have := Complex.arg_eq_pi_iff.mp h
      rw [Complex.mem_slitPlane_iff] at hw
      rcases hw with hr | hi
      · linarith [this.1]
      · exact hi this.2)
  have h1 := harg _ h3s; have h2 := harg _ h4s; have h3 := harg _ h5s; have h4 := harg _ hds
  refine ⟨h0l, h0r, div_pos h1l (by linarith), (div_lt_one (by linarith)).mpr h1r,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

private lemma symVec_invU_core {z : Fin 6 → ℂ} (hU : toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (h0l : 0 < ‖z 5‖ ^ 2) (h0r : ‖z 5‖ ^ 2 < 1)
    (h1l : 0 < ‖z 3‖ ^ 2) (h1r : ‖z 3‖ ^ 2 < 1 - ‖z 5‖ ^ 2) :
    symVec (invU z) = z ∧ ‖zDelta z‖ = 1 := by
  set lam := ‖z 5‖ ^ 2
  set t := ‖z 3‖ ^ 2 / (1 - lam)
  set p1 := Complex.arg (z 3)
  set p2 := Complex.arg (z 4)
  set p3 := Complex.arg (z 5)
  set ed := Complex.exp (Complex.I * (Complex.arg (zDelta z) : ℂ))
  have hcol : ‖z 3‖ ^ 2 + ‖z 4‖ ^ 2 + lam = 1 := by
    simpa [toMat, Matrix.of_apply, lam] using unitary3_col2_normSq hU
  have hnv : ‖z 4‖ ^ 2 = (1 - lam) * (1 - t) := by
    have : 1 - t = (1 - lam - ‖z 3‖ ^ 2) / (1 - lam) := by simp [t]; field_simp [show 1 - lam ≠ 0 by linarith]
    rw [this]; field_simp [show 1 - lam ≠ 0 by linarith]; linarith
  have hnu : ‖z 3‖ ^ 2 = (1 - lam) * t := by
    simp [t]; field_simp [show 1 - lam ≠ 0 by linarith]
  have hpolar : ∀ w : ℂ, w = (‖w‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg w : ℂ)) := fun w => by
    rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have hz3 : (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt t : ℂ) * Complex.exp (Complex.I * (p1 : ℂ)) = z 3 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), ← hnu,
      Real.sqrt_sq (norm_nonneg _), ← hpolar]
  have hz4 : (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt (1 - t) : ℂ) * Complex.exp (Complex.I * (p2 : ℂ)) = z 4 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), ← hnv,
      Real.sqrt_sq (norm_nonneg _), ← hpolar]
  have hz5 : (Real.sqrt lam : ℂ) * Complex.exp (Complex.I * (p3 : ℂ)) = z 5 := by
    simp only [lam, Real.sqrt_sq (norm_nonneg _)]; exact (hpolar _).symm
  set e1 := Complex.exp (Complex.I * (p1 : ℂ))
  set e2 := Complex.exp (Complex.I * (p2 : ℂ))
  set e3 := Complex.exp (Complex.I * (p3 : ℂ))
  set e3c := Complex.exp (-Complex.I * (p3 : ℂ))
  set a00 := e1 ^ 2 * e3c
  set a01 := e1 * e2 * e3c
  set a11 := e2 ^ 2 * e3c
  set rl : ℂ := (Real.sqrt lam : ℂ)
  set ct : ℂ := (Real.sqrt t : ℂ)
  set st : ℂ := (Real.sqrt (1 - t) : ℂ)
  set w00 := z 0 / a00
  set w01 := z 1 / a01
  set w11 := z 2 / a11
  have ha00 : a00 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have ha01 : a01 ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have ha11 : a11 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have h1c := cexp_mul_neg p1; have h2c := cexp_mul_neg p2; have h3c := cexp_mul_neg p3
  have ht_pos : 0 < t := div_pos h1l (by linarith)
  have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr h1r
  have hct_ne : ct ≠ 0 := by
    change ((Real.sqrt t : ℝ) : ℂ) ≠ 0; exact_mod_cast (Real.sqrt_pos.mpr ht_pos).ne'
  have hst_ne : st ≠ 0 := by
    change ((Real.sqrt (1 - t) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - t)).ne'
  have hr_ne : (Real.sqrt (1 - lam) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - lam)).ne'
  have hct2 : ct ^ 2 = (t : ℂ) := by
    rw [show ct = ((Real.sqrt t : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le]
  have hst2 : st ^ 2 = ((1 - t : ℝ) : ℂ) := by
    rw [show st = ((Real.sqrt (1 - t) : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
  have hrl2 : rl ^ 2 = (lam : ℂ) := by
    rw [show rl = ((Real.sqrt lam : ℝ) : ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt h0l.le]
  have hrow_alg : ∀ (rr c1 s1 r1 u1 u2 v3c u1c u2c x0 x1 : ℂ),
      u1 * u1c = 1 → u2 * u2c = 1 → rr ≠ 0 → u1 ≠ 0 → v3c ≠ 0 →
      u1 ^ 2 * v3c * x0 * (rr * c1 * u1c) +
        u1 * u2 * v3c * x1 * (rr * s1 * u2c) +
        rr * c1 * u1 * (r1 * v3c) = 0 →
      c1 * x0 + s1 * x1 = -r1 * c1 := by
    intro rr c1 s1 r1 u1 u2 v3c u1c u2c x0 x1 h1 h2 hrr hu1 hv3 h
    have hf : rr * u1 * v3c ≠ 0 := mul_ne_zero (mul_ne_zero hrr hu1) hv3
    apply mul_left_cancel₀ hf
    linear_combination h - rr * c1 * u1 * v3c * x0 * h1 - rr * s1 * u1 * v3c * x1 * h2
  have hrow02 : ct * w00 + st * w01 = -rl * ct := by
    have h := unitary3_row_eq hU 0 2
    simp only [Fin.reduceEq, ↓reduceIte, toMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] at h
    rw [← hz3, ← hz4, ← hz5] at h
    simp only [star_mul, star_cexp_I] at h
    have hsr : star (Real.sqrt (1 - lam) : ℂ) = (Real.sqrt (1 - lam) : ℂ) := by simp [Complex.star_def]
    have hsc : star ct = ct := by simp [ct, Complex.star_def]
    have hss : star st = st := by simp [st, Complex.star_def]
    have hsl : star rl = rl := by simp [rl, Complex.star_def]
    simp only [show (Real.sqrt t : ℂ) = ct from rfl, show (Real.sqrt (1 - t) : ℂ) = st from rfl,
      show (Real.sqrt lam : ℂ) = rl from rfl, hsr, hsc, hss, hsl] at h
    rw [show z 0 = a00 * w00 from (mul_div_cancel₀ (z 0) ha00).symm,
      show z 1 = a01 * w01 from (mul_div_cancel₀ (z 1) ha01).symm] at h
    exact hrow_alg (Real.sqrt (1 - lam) : ℂ) ct st rl e1 e2 e3c
      (Complex.exp (-Complex.I * (p1 : ℂ))) (Complex.exp (-Complex.I * (p2 : ℂ))) w00 w01
      h1c h2c hr_ne (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (by
        rw [show star e1 = Complex.exp (-Complex.I * (p1 : ℂ)) from star_cexp_I p1,
          show star e2 = Complex.exp (-Complex.I * (p2 : ℂ)) from star_cexp_I p2,
          show star e3 = e3c from star_cexp_I p3] at h
        dsimp only [a00, a01] at h; linear_combination h)
  have hrow12 : ct * w01 + st * w11 = -rl * st := by
    have h := unitary3_row_eq hU 1 2
    simp only [Fin.reduceEq, ↓reduceIte, toMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] at h
    rw [← hz3, ← hz4, ← hz5] at h
    simp only [star_mul, star_cexp_I] at h
    have hsr : star (Real.sqrt (1 - lam) : ℂ) = (Real.sqrt (1 - lam) : ℂ) := by simp [Complex.star_def]
    have hsc : star ct = ct := by simp [ct, Complex.star_def]
    have hss : star st = st := by simp [st, Complex.star_def]
    have hsl : star rl = rl := by simp [rl, Complex.star_def]
    simp only [show (Real.sqrt t : ℂ) = ct from rfl, show (Real.sqrt (1 - t) : ℂ) = st from rfl,
      show (Real.sqrt lam : ℂ) = rl from rfl, hsr, hsc, hss, hsl] at h
    rw [show z 1 = a01 * w01 from (mul_div_cancel₀ (z 1) ha01).symm,
      show z 2 = a11 * w11 from (mul_div_cancel₀ (z 2) ha11).symm] at h
    have h' := hrow_alg (Real.sqrt (1 - lam) : ℂ) st ct rl e2 e1 e3c
      (Complex.exp (-Complex.I * (p2 : ℂ))) (Complex.exp (-Complex.I * (p1 : ℂ))) w11 w01
      h2c h1c hr_ne (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (by
        rw [show star e1 = Complex.exp (-Complex.I * (p1 : ℂ)) from star_cexp_I p1,
          show star e2 = Complex.exp (-Complex.I * (p2 : ℂ)) from star_cexp_I p2,
          show star e3 = e3c from star_cexp_I p3] at h
        dsimp only [a01, a11] at h; linear_combination h)
    linear_combination h'
  set beta := -(w01 / (ct * st) + rl)
  have hbeta_eq : beta = zDelta z := by
    simp only [beta, w01, zDelta, lam, t, p1, p2, p3, a01, e1, e2, e3c, ct, st, rl,
      Real.sqrt_mul ht_pos.le, Complex.ofReal_mul]
    have hexp_eq : Complex.exp (Complex.I * ((p3 - p1 - p2 : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (p1 : ℂ)) * Complex.exp (Complex.I * (p2 : ℂ)) *
          Complex.exp (-Complex.I * (p3 : ℂ)))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hexp_eq]; field_simp [hct_ne, hst_ne, ha01]
    ring
  have hw01 : w01 = -(beta + rl) * ct * st := by
    simp only [beta]; field_simp [hct_ne, hst_ne]; ring
  have hw00 : w00 = beta * ((1 - t : ℝ) : ℂ) - rl * (t : ℂ) := by
    apply mul_left_cancel₀ hct_ne
    have h1 : ct * w00 = -rl * ct - st * (-(beta + rl) * ct * st) := by
      linear_combination hrow02 - st * hw01
    rw [h1]
    have h2 : ct * (beta * ((1 - t : ℝ) : ℂ) - rl * (t : ℂ)) =
        beta * ct * st ^ 2 - rl * ct * ct ^ 2 := by rw [hct2, hst2]; ring
    rw [h2]
    have hsum : ct ^ 2 + st ^ 2 = 1 := by rw [hct2, hst2]; push_cast; ring
    linear_combination rl * ct * hsum
  have hw11 : w11 = beta * (t : ℂ) - rl * ((1 - t : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hst_ne
    have h1 : st * w11 = -rl * st - ct * (-(beta + rl) * ct * st) := by
      linear_combination hrow12 - ct * hw01
    rw [h1]
    have h2 : st * (beta * (t : ℂ) - rl * ((1 - t : ℝ) : ℂ)) =
        beta * st * ct ^ 2 - rl * st * st ^ 2 := by rw [hct2, hst2]; ring
    rw [h2]
    have hsum : ct ^ 2 + st ^ 2 = 1 := by rw [hct2, hst2]; push_cast; ring
    linear_combination rl * st * hsum
  have hbeta_norm : ‖beta‖ = 1 := by
    have h00 := unitary3_row_eq hU 0 0
    have h11 := unitary3_row_eq hU 1 1
    simp only [↓reduceIte, toMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons] at h00 h11
    have ha00s : a00 * star a00 = 1 := by
      simp only [a00, e1, e3c, star_mul, star_pow, star_cexp_I, star_cexp_negI]
      have hp1 : Complex.exp (Complex.I * (p1 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (p1 : ℂ)) ^ 2 = 1 := by
        rw [← mul_pow, h1c]; norm_num
      calc _ = (Complex.exp (Complex.I * (p1 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (p1 : ℂ)) ^ 2) *
               (Complex.exp (Complex.I * (p3 : ℂ)) * Complex.exp (-Complex.I * (p3 : ℂ))) := by ring
        _ = 1 := by rw [hp1, h3c, one_mul]
    have ha01s : a01 * star a01 = 1 := by
      simp only [a01, e1, e2, e3c, star_mul, star_cexp_I, star_cexp_negI]
      calc _ = (Complex.exp (Complex.I * (p1 : ℂ)) * Complex.exp (-Complex.I * (p1 : ℂ))) *
               (Complex.exp (Complex.I * (p2 : ℂ)) * Complex.exp (-Complex.I * (p2 : ℂ))) *
               (Complex.exp (Complex.I * (p3 : ℂ)) * Complex.exp (-Complex.I * (p3 : ℂ))) := by ring
        _ = 1 := by rw [h1c, h2c, h3c]; norm_num
    have ha11s : a11 * star a11 = 1 := by
      simp only [a11, e2, e3c, star_mul, star_pow, star_cexp_I, star_cexp_negI]
      have hp2 : Complex.exp (Complex.I * (p2 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (p2 : ℂ)) ^ 2 = 1 := by
        rw [← mul_pow, h2c]; norm_num
      calc _ = (Complex.exp (Complex.I * (p2 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (p2 : ℂ)) ^ 2) *
               (Complex.exp (Complex.I * (p3 : ℂ)) * Complex.exp (-Complex.I * (p3 : ℂ))) := by ring
        _ = 1 := by rw [hp2, h3c, one_mul]
    have hs0 : z 0 * star (z 0) = w00 * star w00 := by
      rw [show z 0 = a00 * w00 by simp [w00, mul_div_cancel₀ _ ha00], star_mul]
      linear_combination w00 * star w00 * ha00s
    have hs1 : z 1 * star (z 1) = w01 * star w01 := by
      rw [show z 1 = a01 * w01 by simp [w01, mul_div_cancel₀ _ ha01], star_mul]
      linear_combination w01 * star w01 * ha01s
    have hs2 : z 2 * star (z 2) = w11 * star w11 := by
      rw [show z 2 = a11 * w11 by simp [w11, mul_div_cancel₀ _ ha11], star_mul]
      linear_combination w11 * star w11 * ha11s
    have hsum : w00 * star w00 + w01 * star w01 + w01 * star w01 + w11 * star w11 = 1 + (lam : ℂ) := by
      have h00' : w00 * star w00 + w01 * star w01 + ((‖z 3‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hs0, ← hs1, norm_sq_eq_mul_star]; exact h00
      have h11' : w01 * star w01 + w11 * star w11 + ((‖z 4‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hs1, ← hs2, norm_sq_eq_mul_star]; exact h11
      have hc' : ((‖z 3‖ ^ 2 : ℝ) : ℂ) + ((‖z 4‖ ^ 2 : ℝ) : ℂ) + (lam : ℂ) = 1 := by
        exact_mod_cast hcol
      linear_combination h00' + h11' - hc'
    rw [hw00, hw01, hw11] at hsum
    have hst_r : star rl = rl := by simp [rl, Complex.star_def]
    have hst_ct : star ct = ct := by simp [ct, Complex.star_def]
    have hst_st : star st = st := by simp [st, Complex.star_def]
    have hst_t : star (t : ℂ) = (t : ℂ) := by simp [Complex.star_def]
    have hst_tc : star ((1 - t : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) := by simp [Complex.star_def]
    simp only [star_sub, star_neg, star_mul, star_add, hst_r, hst_ct, hst_st, hst_t, hst_tc] at hsum
    have hcs : ct * ct * (st * st) = (t : ℂ) * ((1 - t : ℝ) : ℂ) := by
      rw [← pow_two, ← pow_two, hct2, hst2]
    have hbb : beta * star beta + rl ^ 2 = 1 + (lam : ℂ) := by
      linear_combination hsum -
        2 * (beta + rl) * (star beta + rl) * hcs -
        (beta * star beta + rl ^ 2) * (by push_cast; ring : ((1 - t : ℝ) : ℂ) ^ 2 + 2 * (t : ℂ) * ((1 - t : ℝ) : ℂ) + (t : ℂ) ^ 2 - 1 = 0)
    rw [hrl2] at hbb
    have hns : ((‖beta‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [norm_sq_eq_mul_star]; linear_combination hbb
    have hnsr : ‖beta‖ ^ 2 = 1 := by exact_mod_cast hns
    nlinarith [norm_nonneg beta]
  have hbeta_ed : beta = ed := by
    have h := hpolar (zDelta z)
    rw [← hbeta_eq, hbeta_norm, Complex.ofReal_one, one_mul] at h
    simpa [ed, hbeta_eq] using h
  refine ⟨?_, hbeta_eq ▸ hbeta_norm⟩
  ext i; fin_cases i
  · change a00 * (ed * ((1 - t : ℝ) : ℂ) - rl * (t : ℂ)) = z 0
    rw [← hbeta_ed, ← hw00]; simp [w00, mul_div_cancel₀ _ ha00]
  · change a01 * (-(ed + rl) * ct * st) = z 1
    rw [← hbeta_ed, ← hw01]; simp [w01, mul_div_cancel₀ _ ha01]
  · change a11 * (ed * (t : ℂ) - rl * ((1 - t : ℝ) : ℂ)) = z 2
    rw [← hbeta_ed, ← hw11]; simp [w11, mul_div_cancel₀ _ ha11]
  · exact hz3
  · exact hz4
  · exact hz5

private lemma symVec_invU {z : Fin 6 → ℂ} (hU : toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hz : z ∈ UGood) : symVec (invU z) = z :=
  (symVec_invU_core hU hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1).1

/-! ### Section 4b: Euclidean embedding `eIso` and Gram determinant `det G = 8` -/

private noncomputable def eIso : (Fin 6 → ℂ) ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun z := ![(z 0).re, (z 0).im,
               Real.sqrt 2 * (z 1).re, Real.sqrt 2 * (z 1).im,
               (z 2).re, (z 2).im,
               Real.sqrt 2 * (z 3).re, Real.sqrt 2 * (z 3).im,
               Real.sqrt 2 * (z 4).re, Real.sqrt 2 * (z 4).im,
               (z 5).re, (z 5).im]
  invFun y := ![⟨y 0, y 1⟩,
                ⟨y 2 / Real.sqrt 2, y 3 / Real.sqrt 2⟩,
                ⟨y 4, y 5⟩,
                ⟨y 6 / Real.sqrt 2, y 7 / Real.sqrt 2⟩,
                ⟨y 8 / Real.sqrt 2, y 9 / Real.sqrt 2⟩,
                ⟨y 10, y 11⟩]
  map_add' z w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r z := by ext i; fin_cases i <;> simp <;> ring
  left_inv z := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> apply Complex.ext <;> simp [h2]
  right_inv y := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h2]

private noncomputable def eIsoCLM : (Fin 6 → ℂ) ≃L[ℝ] (Fin 12 → ℝ) :=
  eIso.toContinuousLinearEquiv

private def ip6 (z w : Fin 6 → ℂ) : ℝ :=
  (z 0 * star (w 0)).re + 2 * (z 1 * star (w 1)).re + (z 2 * star (w 2)).re +
  2 * (z 3 * star (w 3)).re + 2 * (z 4 * star (w 4)).re + (z 5 * star (w 5)).re

private lemma dot_eIso (z w : Fin 6 → ℂ) :
    dotProduct (eIso z) (eIso w) = ip6 z w := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, eIso,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ip6, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  linear_combination ((z 1).re * (w 1).re + (z 1).im * (w 1).im +
    (z 3).re * (w 3).re + (z 3).im * (w 3).im +
    (z 4).re * (w 4).re + (z 4).im * (w 4).im) * h2

private lemma ip6_eq_trace (z w : Fin 6 → ℂ) :
    ip6 z w = ((toMat z * (toMat w).conjTranspose).trace).re := by
  simp only [ip6, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.conjTranspose_apply, toMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Complex.add_re, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private def LW_C (W : Matrix (Fin 3) (Fin 3) ℂ) : (Fin 6 → ℂ) →ₗ[ℝ] (Fin 6 → ℂ) where
  toFun z := fromMat (W * toMat z * W.transpose)
  map_add' z w := by
    ext i; fin_cases i <;>
      simp [fromMat, toMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transpose_apply] <;> ring
  map_smul' r z := by
    ext i; fin_cases i <;>
      simp [fromMat, toMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transpose_apply, Complex.real_smul] <;> ring

private lemma ip6_LW_C {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (z w : Fin 6 → ℂ) :
    ip6 (LW_C W z) (LW_C W w) = ip6 z w := by
  rw [ip6_eq_trace, ip6_eq_trace]
  have hsymz : (W * toMat z * W.transpose).IsSymm := by
    change (W * toMat z * W.transpose).transpose = _
    simp [Matrix.transpose_mul, (toMat_isSymm z).eq, Matrix.mul_assoc]
  have hsymw : (W * toMat w * W.transpose).IsSymm := by
    change (W * toMat w * W.transpose).transpose = _
    simp [Matrix.transpose_mul, (toMat_isSymm w).eq, Matrix.mul_assoc]
  change ((toMat (fromMat (W * toMat z * W.transpose)) *
      (toMat (fromMat (W * toMat w * W.transpose))).conjTranspose).trace).re = _
  rw [toMat_fromMat hsymz, toMat_fromMat hsymw]
  have hWW : W.conjTranspose * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hWtWc : W.transpose * W.transpose.conjTranspose = 1 := by
    have : W.transpose.conjTranspose = W.conjTranspose.transpose := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [this, ← Matrix.transpose_mul, hWW, Matrix.transpose_one]
  congr 1
  calc (W * toMat z * W.transpose * (W * toMat w * W.transpose).conjTranspose).trace
      = (W * toMat z * (W.transpose * W.transpose.conjTranspose) *
          (toMat w).conjTranspose * W.conjTranspose).trace := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (W * (toMat z * (toMat w).conjTranspose) * W.conjTranspose).trace := by
          rw [hWtWc, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (W.conjTranspose * (W * (toMat z * (toMat w).conjTranspose))).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((W.conjTranspose * W) * (toMat z * (toMat w).conjTranspose)).trace := by
          rw [Matrix.mul_assoc]
    _ = (toMat z * (toMat w).conjTranspose).trace := by rw [hWW, Matrix.one_mul]

private noncomputable def LW_R (W : Matrix (Fin 3) (Fin 3) ℂ) : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) :=
  eIso.toLinearMap.comp ((LW_C W).comp eIso.symm.toLinearMap)

private lemma dot_LW_R {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 12 → ℝ) :
    dotProduct (LW_R W a) (LW_R W b) = dotProduct a b := by
  simp only [LW_R, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dot_eIso,
    ip6_LW_C hW]
  rw [← dot_eIso]; simp

/-- The orthogonal frame map `Q_inv x : (Fin 6 → ℂ) →ₗ[ℝ] (Fin 6 → ℂ)` taking `dU`
    to `R₃ᵀ (D⁻¹ dU D⁻¹) R₃` with unit phases removed from entries `00, 01, 11, 22`. -/
private noncomputable def Q_inv (x : Fin 6 → ℝ) : (Fin 6 → ℂ) →ₗ[ℝ] (Fin 6 → ℂ) where
  toFun d :=
    let t := x 1; let p1 := x 2; let p2 := x 3; let p3 := x 4; let del := x 5
    let ct : ℂ := (Real.sqrt t : ℂ); let st : ℂ := (Real.sqrt (1 - t) : ℂ)
    let e1c := Complex.exp (-Complex.I * (p1 : ℂ))
    let e2c := Complex.exp (-Complex.I * (p2 : ℂ))
    let e3 := Complex.exp (Complex.I * (p3 : ℂ))
    let e3c := Complex.exp (-Complex.I * (p3 : ℂ))
    let edc := Complex.exp (-Complex.I * (del : ℂ))
    let d00 := e1c ^ 2 * d 0
    let d01 := e1c * e2c * d 1
    let d11 := e2c ^ 2 * d 2
    let du := e1c * d 3
    let dv := e2c * d 4
    let dw := d 5
    ![e3 * ((t : ℂ) * d00 + 2 * ct * st * d01 + ((1 - t : ℝ) : ℂ) * d11),
      e3 * (-ct * st * d00 + ((t - (1 - t) : ℝ) : ℂ) * d01 + ct * st * d11),
      e3 * edc * (((1 - t : ℝ) : ℂ) * d00 - 2 * ct * st * d01 + (t : ℂ) * d11),
      ct * du + st * dv,
      -st * du + ct * dv,
      e3c * dw]
  map_add' d e := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r d := by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring

private lemma ip6_Q_inv {x : Fin 6 → ℝ} (h1l : 0 ≤ x 1) (h1r : x 1 ≤ 1) (d e : Fin 6 → ℂ) :
    ip6 (Q_inv x d) (Q_inv x e) = ip6 d e := by
  have hunit : ∀ (θ : ℝ) (a b : ℂ),
      (Complex.exp (Complex.I * (θ : ℂ)) * a) * star (Complex.exp (Complex.I * (θ : ℂ)) * b) =
        a * star b := fun θ a b => by
    rw [star_mul, star_cexp_I]
    linear_combination (a * star b) * cexp_mul_neg θ
  have hunitn : ∀ (θ : ℝ) (a b : ℂ),
      (Complex.exp (-Complex.I * (θ : ℂ)) * a) * star (Complex.exp (-Complex.I * (θ : ℂ)) * b) =
        a * star b := fun θ a b => by
    rw [star_mul, star_cexp_negI]
    linear_combination (a * star b) * cexp_mul_neg θ
  have h2strip : ∀ a b : ℂ,
      (Complex.exp (Complex.I * (x 4 : ℂ)) * Complex.exp (-Complex.I * (x 5 : ℂ)) * a) *
      star (Complex.exp (Complex.I * (x 4 : ℂ)) * Complex.exp (-Complex.I * (x 5 : ℂ)) * b) =
        a * star b := fun a b => by
    rw [star_mul, star_mul, star_cexp_I, star_cexp_negI]
    have h4 := cexp_mul_neg (x 4)
    have h5 := cexp_mul_neg (x 5)
    linear_combination (a * star b) *
      (Complex.exp (Complex.I * (x 5 : ℂ)) * Complex.exp (-Complex.I * (x 5 : ℂ)) * h4 + h5)
  have hst0 : ∀ (θ : ℝ) (a b : ℂ),
      (Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 * a) *
        star (Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 * b) = a * star b := fun θ a b => by
    calc _ = (Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (-Complex.I * (θ : ℂ)) * a)) *
             star (Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (-Complex.I * (θ : ℂ)) * b)) := by
               simp only [pow_two, mul_assoc]
      _ = (Complex.exp (-Complex.I * (θ : ℂ)) * a) * star (Complex.exp (-Complex.I * (θ : ℂ)) * b) :=
            hunitn θ _ _
      _ = a * star b := hunitn θ _ _
  have hst1 : ∀ (θ1 θ2 : ℝ) (a b : ℂ),
      (Complex.exp (-Complex.I * (θ1 : ℂ)) * Complex.exp (-Complex.I * (θ2 : ℂ)) * a) *
        star (Complex.exp (-Complex.I * (θ1 : ℂ)) * Complex.exp (-Complex.I * (θ2 : ℂ)) * b) =
        a * star b := fun θ1 θ2 a b => by
    calc _ = (Complex.exp (-Complex.I * (θ1 : ℂ)) * (Complex.exp (-Complex.I * (θ2 : ℂ)) * a)) *
             star (Complex.exp (-Complex.I * (θ1 : ℂ)) * (Complex.exp (-Complex.I * (θ2 : ℂ)) * b)) := by
               simp only [mul_assoc]
      _ = (Complex.exp (-Complex.I * (θ2 : ℂ)) * a) * star (Complex.exp (-Complex.I * (θ2 : ℂ)) * b) :=
            hunitn θ1 _ _
      _ = a * star b := hunitn θ2 _ _
  set ct : ℝ := Real.sqrt (x 1); set st : ℝ := Real.sqrt (1 - x 1)
  have hct2 : ct ^ 2 = x 1 := Real.sq_sqrt h1l
  have hst2 : st ^ 2 = 1 - x 1 := Real.sq_sqrt (by linarith)
  have hcs : ((ct ^ 2 + st ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
  have htop : ∀ (a0 a1 a2 b0 b1 b2 : ℂ),
      ((ct ^ 2 : ℝ) * a0 + 2 * ct * st * a1 + (st ^ 2 : ℝ) * a2) *
        star ((ct ^ 2 : ℝ) * b0 + 2 * ct * st * b1 + (st ^ 2 : ℝ) * b2) +
      2 * ((-ct * st * a0 + ((ct ^ 2 - st ^ 2 : ℝ) : ℂ) * a1 + ct * st * a2) *
        star (-ct * st * b0 + ((ct ^ 2 - st ^ 2 : ℝ) : ℂ) * b1 + ct * st * b2)) +
      ((st ^ 2 : ℝ) * a0 - 2 * ct * st * a1 + (ct ^ 2 : ℝ) * a2) *
        star ((st ^ 2 : ℝ) * b0 - 2 * ct * st * b1 + (ct ^ 2 : ℝ) * b2) =
      a0 * star b0 + 2 * (a1 * star b1) + a2 * star b2 := fun a0 a1 a2 b0 b1 b2 => by
    simp only [star_add, star_sub, star_mul, star_neg, star_ofNat, Complex.star_def,
      Complex.conj_ofReal]
    push_cast at hcs ⊢
    linear_combination
      ((a0 * starRingEnd ℂ b0 + 2 * a1 * starRingEnd ℂ b1 + a2 * starRingEnd ℂ b2) *
        ((ct : ℂ) ^ 2 + (st : ℂ) ^ 2 + 1)) * hcs
  have hbot : ∀ (a3 a4 b3 b4 : ℂ),
      ((ct : ℂ) * a3 + (st : ℂ) * a4) * star ((ct : ℂ) * b3 + (st : ℂ) * b4) +
      (-(st : ℂ) * a3 + (ct : ℂ) * a4) * star (-(st : ℂ) * b3 + (ct : ℂ) * b4) =
      a3 * star b3 + a4 * star b4 := fun a3 a4 b3 b4 => by
    simp only [star_add, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
    push_cast at hcs ⊢
    linear_combination (a3 * starRingEnd ℂ b3 + a4 * starRingEnd ℂ b4) * hcs
  have htop' := htop
    (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * d 0)
    (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * d 1)
    (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * d 2)
    (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * e 0)
    (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * e 1)
    (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * e 2)
  rw [hst0, hst1, hst0] at htop'
  have hbot' := hbot
    (Complex.exp (-Complex.I * (x 2 : ℂ)) * d 3)
    (Complex.exp (-Complex.I * (x 3 : ℂ)) * d 4)
    (Complex.exp (-Complex.I * (x 2 : ℂ)) * e 3)
    (Complex.exp (-Complex.I * (x 3 : ℂ)) * e 4)
  rw [hunitn, hunitn] at hbot'
  have hsumC :
      ((ct ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * d 0) +
        2 * (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * d 1) +
        ((st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * d 2) |>
      fun w0 =>
      (-(ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * d 0) +
        ((ct ^ 2 - st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * d 1) +
        (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * d 2)) |>
      fun w1 =>
      (((st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * d 0) -
        2 * (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * d 1) +
        ((ct ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * d 2)) |>
      fun w2 =>
      ((ct : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * d 3) + (st : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) * d 4)) |>
      fun w3 =>
      (-(st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * d 3) + (ct : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) * d 4)) |>
      fun w4 =>
      w0 * star (((ct ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * e 0) +
          2 * (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * e 1) +
          ((st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * e 2)) +
        2 * (w1 * star (-(ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * e 0) +
          ((ct ^ 2 - st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * e 1) +
          (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * e 2))) +
        w2 * star (((st ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * e 0) -
          2 * (ct : ℂ) * (st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) * e 1) +
          ((ct ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * e 2)) +
        2 * (w3 * star ((ct : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * e 3) +
          (st : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) * e 4))) +
        2 * (w4 * star (-(st : ℂ) * (Complex.exp (-Complex.I * (x 2 : ℂ)) * e 3) +
          (ct : ℂ) * (Complex.exp (-Complex.I * (x 3 : ℂ)) * e 4))) +
        d 5 * star (e 5) =
      d 0 * star (e 0) + 2 * (d 1 * star (e 1)) + d 2 * star (e 2) +
        2 * (d 3 * star (e 3)) + 2 * (d 4 * star (e 4)) + d 5 * star (e 5) := by
    linear_combination htop' + 2 * hbot'
  simp only [ip6, Q_inv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hunit, hunitn, h2strip]
  have hre := congrArg Complex.re hsumC
  rw [hct2, hst2] at hre
  simpa only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero, add_assoc] using hre

/-- The coordinate change matrix `C_mat x` mapping `(dλ, dt, dφ₁, dφ₂, dφ₃, dδ)`
    to `(dλ, dδ', dφ₃, a11, dθ, a12)`. -/
private noncomputable def C_mat (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let t := x 1
  let ct := Real.sqrt t; let st := Real.sqrt (1 - t)
  Matrix.of ![![1, 0, 0, 0, 0, 0],
    ![0, 0, 2 * (1 - t), 2 * t, -1, 1],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, t, 1 - t, 0, 0],
    ![0, -(1 / (2 * ct * st)), 0, 0, 0, 0],
    ![0, 0, -ct * st, ct * st, 0, 0]]

/-- The linear map `B_map x` mapping `(dλ, dδ', dφ₃, a11, dθ, a12)` to `Q_inv x (dU)`. -/
private noncomputable def B_map (x : Fin 6 → ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℂ) where
  toFun v :=
    let lam := x 0; let del := x 5
    let rl := Real.sqrt lam; let r := Real.sqrt (1 - lam)
    let ed := Complex.exp (Complex.I * (del : ℂ))
    let dlam := v 0; let dd' := v 1; let dp3 := v 2; let a11 := v 3; let dth := v 4; let a12 := v 5
    ![⟨-dlam / (2 * rl), rl * (dp3 - 2 * a11)⟩,
      -(dth : ℂ) * (ed + (rl : ℂ)) + Complex.I * (a12 : ℂ) * (ed - (rl : ℂ)),
      ⟨0, dd'⟩,
      ⟨-dlam / (2 * r), r * a11⟩,
      (r : ℂ) * ⟨dth, a12⟩,
      ⟨dlam / (2 * rl), rl * dp3⟩]
  map_add' v w := by ext i; fin_cases i <;> apply Complex.ext <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma det_C_mat {x : Fin 6 → ℝ} (h1l : 0 < x 1) (h1r : x 1 < 1) :
    (C_mat x).det = -(1 / 2 : ℝ) := by
  have hct : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.mpr h1l).ne'
  have hst : Real.sqrt (1 - x 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  let M : Matrix (Fin 6) (Fin 6) ℝ := C_mat x
  have hM0 : M.det = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single 0]
    · simp [M, C_mat]
    · intro j _ hj; fin_cases j <;> simp_all [M, C_mat]
    · simp
  let M1 := M.submatrix Fin.succ Fin.succ
  have hM1 : M1.det = M1 3 0 * (-1) ^ (3 : ℕ) * (M1.submatrix (Fin.succAbove 3) Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 3]
    · simp only [show (3 : Fin 5).val = 3 from rfl]
      ring
    · intro i _ hi; fin_cases i <;> simp_all [M1, M, C_mat]
    · simp
  let M2 := M1.submatrix (Fin.succAbove 3) Fin.succ
  have hM2 : M2.det = -((M2.submatrix (Fin.succAbove 1) (Fin.succAbove 2)).det) := by
    rw [Matrix.det_succ_row M2 1]
    rw [Finset.sum_eq_single 2]
    · have : M2 1 2 = 1 := by simp [M2, M1, M, C_mat, Fin.succAbove]
      rw [this]; norm_num
    · intro j _ hj; fin_cases j <;> simp_all [M2, M1, M, C_mat, Fin.succAbove]
    · simp
  let M3 := M2.submatrix (Fin.succAbove 1) (Fin.succAbove 2)
  have hM3 : M3.det = (M3.submatrix Fin.succ (Fin.succAbove 2)).det := by
    rw [Matrix.det_succ_column M3 2]
    rw [Finset.sum_eq_single 0]
    · have : M3 0 2 = 1 := by simp [M3, M2, M1, M, C_mat, Fin.succAbove]
      rw [this]; norm_num
    · intro i _ hi
      fin_cases i
      · exact absurd rfl hi
      · have h0 : M3 1 2 = 0 := by simp [M3, M2, M1, M, C_mat, Fin.succAbove]
        simp [h0]
      · have h0 : M3 2 2 = 0 := by simp [M3, M2, M1, M, C_mat, Fin.succAbove]
        simp [h0]
    · simp
  let M4 := M3.submatrix Fin.succ (Fin.succAbove 2)
  rw [show (C_mat x).det = M.det from rfl, hM0, hM1, hM2, hM3,
    show (M3.submatrix Fin.succ (Fin.succAbove 2)).det = M4.det from rfl, Matrix.det_fin_two]
  have hval : M1 3 0 = -(1 / (2 * Real.sqrt (x 1) * Real.sqrt (1 - x 1))) := by simp [M1, M, C_mat]
  have ha : M4 0 0 = x 1 := by simp [M4, M3, M2, M1, M, C_mat, Fin.succAbove]
  have hb : M4 0 1 = 1 - x 1 := by simp [M4, M3, M2, M1, M, C_mat, Fin.succAbove]
  have hc : M4 1 0 = -Real.sqrt (x 1) * Real.sqrt (1 - x 1) := by simp [M4, M3, M2, M1, M, C_mat, Fin.succAbove]
  have hd : M4 1 1 = Real.sqrt (x 1) * Real.sqrt (1 - x 1) := by simp [M4, M3, M2, M1, M, C_mat, Fin.succAbove]
  rw [hval, ha, hb, hc, hd]
  field_simp [hct, hst]
  ring

private noncomputable def B_gram (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let lam := x 0; let del := x 5
  let rl := Real.sqrt lam
  Matrix.of ![![1 / (2 * lam * (1 - lam)), 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 2 * lam, -2 * lam, 0, 0],
    ![0, 0, -2 * lam, 2 + 2 * lam, 0, 0],
    ![0, 0, 0, 0, 4 * (1 + rl * Real.cos del), 4 * rl * Real.sin del],
    ![0, 0, 0, 0, 4 * rl * Real.sin del, 4 * (1 - rl * Real.cos del)]]

private lemma ip6_B_map {x : Fin 6 → ℝ} (h0l : 0 < x 0) (h0r : x 0 < 1) (v w : Fin 6 → ℝ) :
    ip6 (B_map x v) (B_map x w) = dotProduct v ((B_gram x).mulVec w) := by
  have hrl2 : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt h0l.le
  have hr2 : Real.sqrt (1 - x 0) ^ 2 = 1 - x 0 := Real.sq_sqrt (by linarith)
  have hrl_ne : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr h0l).ne'
  have hr_ne : Real.sqrt (1 - x 0) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hcs : Real.cos (x 5) ^ 2 + Real.sin (x 5) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 5)
  have he_re : (Complex.exp (Complex.I * (x 5 : ℂ))).re = Real.cos (x 5) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have he_im : (Complex.exp (Complex.I * (x 5 : ℂ))).im = Real.sin (x 5) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  simp only [ip6, B_map, B_gram, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, he_re, he_im]
  field_simp [hrl_ne, hr_ne, show x 0 ≠ 0 by linarith, show 1 - x 0 ≠ 0 by linarith]
  ring_nf
  rw [show Real.sqrt (x 0) ^ 4 = (Real.sqrt (x 0) ^ 2) ^ 2 by ring,
    show Real.sqrt (1 - x 0) ^ 4 = (Real.sqrt (1 - x 0) ^ 2) ^ 2 by ring,
    hrl2, hr2]
  rw [show Real.sin (x 5) ^ 2 = 1 - Real.cos (x 5) ^ 2 by linarith [hcs]]
  ring

private lemma det_B_gram {x : Fin 6 → ℝ} (h0l : 0 < x 0) (h0r : x 0 < 1) :
    (B_gram x).det = 32 := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := B_gram x
  have hM0 : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; fin_cases j <;> simp_all [M, B_gram]
    · simp
  let M1 := M.submatrix Fin.succ Fin.succ
  have hM1 : M1.det = M1 0 0 * (M1.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; fin_cases j <;> simp_all [M1, M, B_gram]
    · simp
  let M2 := M1.submatrix Fin.succ Fin.succ
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨i.1 + 2, by omega⟩
      invFun := fun k => if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
      left_inv := fun s => by cases s with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  have hM2 : M2.det = (Matrix.fromBlocks
      (Matrix.of ![![M2 0 0, M2 0 1], ![M2 1 0, M2 1 1]]) 0 0
      (Matrix.of ![![M2 2 2, M2 2 3], ![M2 3 2, M2 3 3]])).det := by
    have hre := Matrix.det_reindex_self e.symm M2
    rw [← hre]
    congr 1; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.fromBlocks, M2, M1, M, B_gram]
  rw [show (B_gram x).det = M.det from rfl, hM0, hM1, hM2, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [M2, M1, M, B_gram, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.head_cons]
  have hrl2 : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt h0l.le
  have hcs : Real.cos (x 5) ^ 2 + Real.sin (x 5) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 5)
  field_simp [show x 0 ≠ 0 by linarith, show 1 - x 0 ≠ 0 by linarith]
  nlinarith [hrl2, hcs]

private noncomputable def G_mat (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (C_mat x).transpose * B_gram x * C_mat x

private lemma det_G_mat_gen {x : Fin 6 → ℝ}
    (h0l : 0 < x 0) (h0r : x 0 < 1) (h1l : 0 < x 1) (h1r : x 1 < 1) :
    (G_mat x).det = 8 := by
  simp only [G_mat, Matrix.det_mul, Matrix.det_transpose, det_C_mat h1l h1r, det_B_gram h0l h0r]
  norm_num

private lemma det_G_mat {x : Fin 6 → ℝ} (hx : x ∈ Ω) : (G_mat x).det = 8 :=
  det_G_mat_gen hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1

/-! ### Section 4c: Derivative of `symVec` and `invU`, and `|det DΦ_W| = 1` -/

private noncomputable def J_sym (x : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℂ) :=
  let lam := x 0; let t := x 1; let p1 := x 2; let p2 := x 3; let p3 := x 4; let d := x 5
  let r : ℝ := Real.sqrt (1 - lam); let rl : ℝ := Real.sqrt lam
  let ct : ℝ := Real.sqrt t; let st : ℝ := Real.sqrt (1 - t)
  let dr : ℝ := -(1 / (2 * r)); let drl : ℝ := 1 / (2 * rl)
  let dct : ℝ := 1 / (2 * ct); let dst : ℝ := -(1 / (2 * st))
  let e1 := Complex.exp (Complex.I * (p1 : ℂ))
  let e2 := Complex.exp (Complex.I * (p2 : ℂ))
  let e3 := Complex.exp (Complex.I * (p3 : ℂ))
  let e3c := Complex.exp (-Complex.I * (p3 : ℂ))
  let ed := Complex.exp (Complex.I * (d : ℂ))
  let L : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℂ) :=
    { toFun := fun v =>
        let dl := v 0; let dt := v 1; let dp1 := v 2; let dp2 := v 3; let dp3 := v 4; let dd := v 5
        let A00 := ed * ((1 - t : ℝ) : ℂ) - (rl : ℂ) * (t : ℂ)
        let dA00 := Complex.I * (dd : ℂ) * ed * ((1 - t : ℝ) : ℂ) - ed * (dt : ℂ) -
                    ((drl * dl : ℝ) : ℂ) * (t : ℂ) - (rl : ℂ) * (dt : ℂ)
        let A01 := -(ed + (rl : ℂ)) * (ct : ℂ) * (st : ℂ)
        let dA01 := -(Complex.I * (dd : ℂ) * ed + ((drl * dl : ℝ) : ℂ)) * (ct : ℂ) * (st : ℂ) -
                    (ed + (rl : ℂ)) * (((dct * st + ct * dst) * dt : ℝ) : ℂ)
        let A11 := ed * (t : ℂ) - (rl : ℂ) * ((1 - t : ℝ) : ℂ)
        let dA11 := Complex.I * (dd : ℂ) * ed * (t : ℂ) + ed * (dt : ℂ) -
                    ((drl * dl : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) + (rl : ℂ) * (dt : ℂ)
        ![e1 ^ 2 * e3c * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * A00 + dA00),
          e1 * e2 * e3c * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * A01 + dA01),
          e2 ^ 2 * e3c * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * A11 + dA11),
          e1 * ((((dr * dl) * ct + r * (dct * dt) : ℝ) : ℂ) + Complex.I * (dp1 : ℂ) * (r : ℂ) * (ct : ℂ)),
          e2 * ((((dr * dl) * st + r * (dst * dt) : ℝ) : ℂ) + Complex.I * (dp2 : ℂ) * (r : ℂ) * (st : ℂ)),
          e3 * (((drl * dl : ℝ) : ℂ) + Complex.I * (dp3 : ℂ) * (rl : ℂ))]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring }
  L.toContinuousLinearMap

private lemma hasFDerivAt_symVec_gen {x : Fin 6 → ℝ}
    (h0l : 0 < x 0) (h0r : x 0 < 1) (h1l : 0 < x 1) (h1r : x 1 < 1) :
    HasFDerivAt symVec (J_sym x) x := by
  have hcoord : ∀ i : Fin 6,
      HasFDerivAt (fun y : Fin 6 → ℝ => y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hof : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => (y i : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)) x :=
    fun i => Complex.ofRealCLM.hasFDerivAt.comp x (hcoord i)
  have hexp : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => Complex.exp (Complex.I * (y i : ℂ)))
      ((Complex.exp (Complex.I * (x i : ℂ)) * Complex.I) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i))) x := fun i => by
    have h1 : HasFDerivAt (fun y : Fin 6 → ℝ => Complex.I * (y i : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i))) x :=
      (hof i).const_mul Complex.I
    have h2 : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (Complex.I * (x i : ℂ)))).restrictScalars ℝ)
        (Complex.I * (x i : ℂ)) := by
      have hd := (Complex.hasDerivAt_exp (Complex.I * (x i : ℂ))).hasFDerivAt.restrictScalars ℝ
      refine hd.congr_fderiv ?_; ext z; simp [mul_comm]
    refine (h2.comp x h1).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hexpn : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => Complex.exp (-Complex.I * (y i : ℂ)))
      ((Complex.exp (-Complex.I * (x i : ℂ)) * (-Complex.I)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i))) x := fun i => by
    have h1 : HasFDerivAt (fun y : Fin 6 → ℝ => -Complex.I * (y i : ℂ))
        ((-Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i))) x :=
      (hof i).const_mul (-Complex.I)
    have h2 : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (-Complex.I * (x i : ℂ)))).restrictScalars ℝ)
        (-Complex.I * (x i : ℂ)) := by
      have hd := (Complex.hasDerivAt_exp (-Complex.I * (x i : ℂ))).hasFDerivAt.restrictScalars ℝ
      refine hd.congr_fderiv ?_; ext z; simp [mul_comm]
    refine (h2.comp x h1).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hsqrt : ∀ (i : Fin 6), x i ≠ 0 →
      HasFDerivAt (fun y : Fin 6 → ℝ => ((Real.sqrt (y i) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((1 / (2 * Real.sqrt (x i))) • ContinuousLinearMap.proj (R := ℝ) i)) x :=
    fun i hne => Complex.ofRealCLM.hasFDerivAt.comp x ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x (hcoord i))
  have hsqrt1 : ∀ (i : Fin 6), 1 - x i ≠ 0 →
      HasFDerivAt (fun y : Fin 6 → ℝ => ((Real.sqrt (1 - y i) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((-(1 / (2 * Real.sqrt (1 - x i)))) • ContinuousLinearMap.proj (R := ℝ) i)) x :=
    fun i hne => by
      have hsub : HasFDerivAt (fun y : Fin 6 → ℝ => 1 - y i) (-(ContinuousLinearMap.proj (R := ℝ) i)) x :=
        ((hasFDerivAt_const (1 : ℝ) x).sub (hcoord i)).congr_fderiv (by ext v; simp)
      refine (Complex.ofRealCLM.hasFDerivAt.comp x ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x hsub)).congr_fderiv ?_
      ext v; simp
  have h1s : ∀ (i : Fin 6), HasFDerivAt (fun y : Fin 6 → ℝ => ((1 - y i : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-(ContinuousLinearMap.proj (R := ℝ) i))) x := fun i => by
    have hsub : HasFDerivAt (fun y : Fin 6 → ℝ => 1 - y i) (-(ContinuousLinearMap.proj (R := ℝ) i)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hcoord i)).congr_fderiv (by ext v; simp)
    exact Complex.ofRealCLM.hasFDerivAt.comp x hsub
  have hr := hsqrt1 0 (by linarith)
  have hrl := hsqrt 0 h0l.ne'
  have hct := hsqrt 1 h1l.ne'
  have hst := hsqrt1 1 (by linarith)
  have he1 := hexp 2
  have he2 := hexp 3
  have he3 := hexp 4
  have he3c := hexpn 4
  have hed := hexp 5
  have h1t := h1s 1
  have ht := hof 1
  have hcomp : ∀ i : Fin 6, HasFDerivAt (fun y => symVec y i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (J_sym x)) x := by
    intro i; fin_cases i
    · refine (((he1.pow 2).mul he3c).mul ((hed.mul h1t).sub (hrl.mul ht))).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
    · refine (((he1.mul he2).mul he3c).mul (((hed.add hrl).neg.mul hct).mul hst)).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
    · refine (((he2.pow 2).mul he3c).mul ((hed.mul ht).sub (hrl.mul h1t))).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
    · refine ((hr.mul hct).mul he1).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
    · refine ((hr.mul hst).mul he2).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
    · refine (hrl.mul he3).congr_fderiv ?_
      ext v; simp [J_sym, smul_eq_mul]; ring
  exact (hasFDerivAt_pi.mpr hcomp).congr_fderiv (by ext v i; simp)

private lemma Q_inv_J_sym_eq_gen {x : Fin 6 → ℝ}
    (h0l : 0 < x 0) (h0r : x 0 < 1) (h1l : 0 < x 1) (h1r : x 1 < 1) (v : Fin 6 → ℝ) :
    Q_inv x (J_sym x v) = B_map x ((C_mat x).mulVec v) := by
  have h1 := cexp_mul_neg (x 2); have h2 := cexp_mul_neg (x 3)
  have h3 := cexp_mul_neg (x 4); have hd := cexp_mul_neg (x 5)
  have h1c : Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 2 : ℂ)) = 1 := by
    rw [mul_comm]; exact h1
  have h2c : Complex.exp (-Complex.I * (x 3 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ)) = 1 := by
    rw [mul_comm]; exact h2
  have h3c : Complex.exp (-Complex.I * (x 4 : ℂ)) * Complex.exp (Complex.I * (x 4 : ℂ)) = 1 := by
    rw [mul_comm]; exact h3
  have hdc : Complex.exp (-Complex.I * (x 5 : ℂ)) * Complex.exp (Complex.I * (x 5 : ℂ)) = 1 := by
    rw [mul_comm]; exact hd
  have h1p : Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 * Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2 = 1 := by
    rw [← mul_pow, h1c]; norm_num
  have h2p : Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 * Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2 = 1 := by
    rw [← mul_pow, h2c]; norm_num
  have h1p2 : Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) *
      (Complex.exp (Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ))) = 1 := by
    calc _ = (Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 2 : ℂ))) *
             (Complex.exp (-Complex.I * (x 3 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ))) := by ring
      _ = 1 := by rw [h1c, h2c, one_mul]
  have hkill0 : ∀ a : ℂ,
      Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 *
        (Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (x 4 : ℂ)) * a) =
        Complex.exp (-Complex.I * (x 4 : ℂ)) * a := fun a => by
    linear_combination (Complex.exp (-Complex.I * (x 4 : ℂ)) * a) * h1p
  have hkill1 : ∀ b : ℂ,
      Complex.exp (-Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ)) *
        (Complex.exp (Complex.I * (x 2 : ℂ)) * Complex.exp (Complex.I * (x 3 : ℂ)) *
          Complex.exp (-Complex.I * (x 4 : ℂ)) * b) =
        Complex.exp (-Complex.I * (x 4 : ℂ)) * b := fun b => by
    linear_combination (Complex.exp (-Complex.I * (x 4 : ℂ)) * b) * h1p2
  have hkill2 : ∀ c : ℂ,
      Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 *
        (Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (x 4 : ℂ)) * c) =
        Complex.exp (-Complex.I * (x 4 : ℂ)) * c := fun c => by
    linear_combination (Complex.exp (-Complex.I * (x 4 : ℂ)) * c) * h2p
  have hfactor : ∀ (u w z k1 k2 k3 : ℂ),
      Complex.exp (Complex.I * (x 4 : ℂ)) *
        (k1 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * u) +
         k2 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * w) +
         k3 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * z)) =
      k1 * u + k2 * w + k3 * z := fun u w z k1 k2 k3 => by
    linear_combination (k1 * u + k2 * w + k3 * z) * h3
  have hfactorD : ∀ (u w z k1 k2 k3 : ℂ),
      Complex.exp (Complex.I * (x 4 : ℂ)) * Complex.exp (-Complex.I * (x 5 : ℂ)) *
        (k1 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * u) +
         k2 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * w) +
         k3 * (Complex.exp (-Complex.I * (x 4 : ℂ)) * z)) =
      Complex.exp (-Complex.I * (x 5 : ℂ)) * (k1 * u + k2 * w + k3 * z) := fun u w z k1 k2 k3 => by
    linear_combination (Complex.exp (-Complex.I * (x 5 : ℂ)) * (k1 * u + k2 * w + k3 * z)) * h3
  have hk0 : ∀ a : ℂ, Complex.exp (-Complex.I * (x 2 : ℂ)) * (Complex.exp (Complex.I * (x 2 : ℂ)) * a) = a :=
    fun a => by linear_combination a * h1c
  have hk1 : ∀ a : ℂ, Complex.exp (-Complex.I * (x 3 : ℂ)) * (Complex.exp (Complex.I * (x 3 : ℂ)) * a) = a :=
    fun a => by linear_combination a * h2c
  have hk3 : ∀ a : ℂ, Complex.exp (-Complex.I * (x 4 : ℂ)) * (Complex.exp (Complex.I * (x 4 : ℂ)) * a) = a :=
    fun a => by linear_combination a * h3c
  set ct : ℝ := Real.sqrt (x 1); set st : ℝ := Real.sqrt (1 - x 1)
  set rl : ℝ := Real.sqrt (x 0); set r : ℝ := Real.sqrt (1 - x 0)
  set ed : ℂ := Complex.exp (Complex.I * (x 5 : ℂ))
  set edc : ℂ := Complex.exp (-Complex.I * (x 5 : ℂ))
  have hct_rn : ct ≠ 0 := (Real.sqrt_pos.mpr h1l).ne'
  have hst_rn : st ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hrl_rn : rl ≠ 0 := (Real.sqrt_pos.mpr h0l).ne'
  have hr_rn : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hct2r : ct ^ 2 = x 1 := Real.sq_sqrt h1l.le
  have hst2r : st ^ 2 = 1 - x 1 := Real.sq_sqrt (by linarith)
  have hct_ne : (ct : ℂ) ≠ 0 := by exact_mod_cast hct_rn
  have hst_ne : (st : ℂ) ≠ 0 := by exact_mod_cast hst_rn
  have hrl_ne : (rl : ℂ) ≠ 0 := by exact_mod_cast hrl_rn
  have hct2 : (ct : ℂ) ^ 2 = (x 1 : ℂ) := by exact_mod_cast hct2r
  have hst2 : (st : ℂ) ^ 2 = ((1 - x 1 : ℝ) : ℂ) := by exact_mod_cast hst2r
  -- Pure algebraic identities in ct, st, rl, r, ed (instant < 0.05s each!)
  have he0 : ∀ (dl dt dp1 dp2 dp3 dd : ℝ),
      let A00 := ed * (st ^ 2 : ℝ) - (rl : ℂ) * (ct ^ 2 : ℝ)
      let dA00 := Complex.I * dd * ed * (st ^ 2 : ℝ) - ed * dt - (dl / (2 * rl) : ℝ) * (ct ^ 2 : ℝ) - rl * dt
      let A01 := -(ed + rl) * ct * st
      let dA01 := -(Complex.I * dd * ed + (dl / (2 * rl) : ℝ)) * ct * st - (ed + rl) * (((1 / (2 * ct) * st + ct * -(1 / (2 * st))) * dt : ℝ) : ℂ)
      let A11 := ed * (ct ^ 2 : ℝ) - (rl : ℂ) * (st ^ 2 : ℝ)
      let dA11 := Complex.I * dd * ed * (ct ^ 2 : ℝ) + ed * dt - (dl / (2 * rl) : ℝ) * (st ^ 2 : ℝ) + rl * dt
      (ct ^ 2 : ℝ) * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * A00 + dA00) +
      2 * ct * st * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * A01 + dA01) +
      (st ^ 2 : ℝ) * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * A11 + dA11) =
      ⟨-dl / (2 * rl), rl * (dp3 - 2 * (ct ^ 2 * dp1 + st ^ 2 * dp2))⟩ := by
    intro dl dt dp1 dp2 dp3 dd
    have hsum : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
    have hval : (ct ^ 2 : ℝ) * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * (ed * (st ^ 2 : ℝ) - (rl : ℂ) * (ct ^ 2 : ℝ)) +
          (Complex.I * dd * ed * (st ^ 2 : ℝ) - ed * dt - (dl / (2 * rl) : ℝ) * (ct ^ 2 : ℝ) - rl * dt)) +
        2 * ct * st * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * (-(ed + rl) * ct * st) +
          (-(Complex.I * dd * ed + (dl / (2 * rl) : ℝ)) * ct * st - (ed + rl) * (((1 / (2 * ct) * st + ct * -(1 / (2 * st))) * dt : ℝ) : ℂ))) +
        (st ^ 2 : ℝ) * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * (ed * (ct ^ 2 : ℝ) - (rl : ℂ) * (st ^ 2 : ℝ)) +
          (Complex.I * dd * ed * (ct ^ 2 : ℝ) + ed * dt - (dl / (2 * rl) : ℝ) * (st ^ 2 : ℝ) + rl * dt)) =
        ((-dl / (2 * rl) : ℝ) : ℂ) + Complex.I * ((rl * (dp3 - 2 * (ct ^ 2 * dp1 + st ^ 2 * dp2)) : ℝ) : ℂ) := by
      have hc2 : (ct : ℂ) ^ 2 = 1 - (st : ℂ) ^ 2 := by linear_combination hsum
      push_cast
      field_simp [hct_ne, hst_ne, hrl_ne]
      ring_nf
      rw [show (ct : ℂ) ^ 4 = ((ct : ℂ) ^ 2) ^ 2 by ring, hc2]
      ring
    exact hval.trans (by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
          zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] <;>
        ring)
  have he1 : ∀ (dl dt dp1 dp2 dp3 dd : ℝ),
      let A00 := ed * (st ^ 2 : ℝ) - (rl : ℂ) * (ct ^ 2 : ℝ)
      let dA00 := Complex.I * dd * ed * (st ^ 2 : ℝ) - ed * dt - (dl / (2 * rl) : ℝ) * (ct ^ 2 : ℝ) - rl * dt
      let A01 := -(ed + rl) * ct * st
      let dA01 := -(Complex.I * dd * ed + (dl / (2 * rl) : ℝ)) * ct * st - (ed + rl) * (((1 / (2 * ct) * st + ct * -(1 / (2 * st))) * dt : ℝ) : ℂ)
      let A11 := ed * (ct ^ 2 : ℝ) - (rl : ℂ) * (st ^ 2 : ℝ)
      let dA11 := Complex.I * dd * ed * (ct ^ 2 : ℝ) + ed * dt - (dl / (2 * rl) : ℝ) * (st ^ 2 : ℝ) + rl * dt;
      Neg.neg ((ct : ℂ) * st) * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * A00 + dA00) +
      ((ct ^ 2 - st ^ 2 : ℝ) : ℂ) * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * A01 + dA01) +
      ct * st * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * A11 + dA11) =
      -((-(1 / (2 * ct * st)) * dt : ℝ) : ℂ) * (ed + rl) +
        Complex.I * ((-ct * st * dp1 + ct * st * dp2 : ℝ) : ℂ) * (ed - rl) := by
    intro dl dt dp1 dp2 dp3 dd
    have hsum : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
    have hc2 : (ct : ℂ) ^ 2 = 1 - (st : ℂ) ^ 2 := by linear_combination hsum
    push_cast
    field_simp [hct_ne, hst_ne, hrl_ne]
    ring_nf
    try rw [show (ct : ℂ) ^ 5 = (ct : ℂ) * ((ct : ℂ) ^ 2) ^ 2 by ring]
    try rw [show (ct : ℂ) ^ 4 = ((ct : ℂ) ^ 2) ^ 2 by ring]
    try rw [show (ct : ℂ) ^ 3 = (ct : ℂ) * (ct : ℂ) ^ 2 by ring]
    rw [hc2]
    ring
  have he2 : ∀ (dl dt dp1 dp2 dp3 dd : ℝ),
      let A00 := ed * (st ^ 2 : ℝ) - (rl : ℂ) * (ct ^ 2 : ℝ)
      let dA00 := Complex.I * dd * ed * (st ^ 2 : ℝ) - ed * dt - (dl / (2 * rl) : ℝ) * (ct ^ 2 : ℝ) - rl * dt
      let A01 := -(ed + rl) * ct * st
      let dA01 := -(Complex.I * dd * ed + (dl / (2 * rl) : ℝ)) * ct * st - (ed + rl) * (((1 / (2 * ct) * st + ct * -(1 / (2 * st))) * dt : ℝ) : ℂ)
      let A11 := ed * (ct ^ 2 : ℝ) - (rl : ℂ) * (st ^ 2 : ℝ)
      let dA11 := Complex.I * dd * ed * (ct ^ 2 : ℝ) + ed * dt - (dl / (2 * rl) : ℝ) * (st ^ 2 : ℝ) + rl * dt
      edc * ((st ^ 2 : ℝ) * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * A00 + dA00) -
        2 * ct * st * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * A01 + dA01) +
        (ct ^ 2 : ℝ) * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * A11 + dA11)) =
      ⟨0, 2 * st ^ 2 * dp1 + 2 * ct ^ 2 * dp2 - dp3 + dd⟩ := by
    intro dl dt dp1 dp2 dp3 dd
    have hval : edc * ((st ^ 2 : ℝ) * (Complex.I * ((2 * dp1 - dp3 : ℝ) : ℂ) * (ed * (st ^ 2 : ℝ) - (rl : ℂ) * (ct ^ 2 : ℝ)) +
          (Complex.I * dd * ed * (st ^ 2 : ℝ) - ed * dt - (dl / (2 * rl) : ℝ) * (ct ^ 2 : ℝ) - rl * dt)) -
        2 * ct * st * (Complex.I * ((dp1 + dp2 - dp3 : ℝ) : ℂ) * (-(ed + rl) * ct * st) +
          (-(Complex.I * dd * ed + (dl / (2 * rl) : ℝ)) * ct * st - (ed + rl) * (((1 / (2 * ct) * st + ct * -(1 / (2 * st))) * dt : ℝ) : ℂ))) +
        (ct ^ 2 : ℝ) * (Complex.I * ((2 * dp2 - dp3 : ℝ) : ℂ) * (ed * (ct ^ 2 : ℝ) - (rl : ℂ) * (st ^ 2 : ℝ)) +
          (Complex.I * dd * ed * (ct ^ 2 : ℝ) + ed * dt - (dl / (2 * rl) : ℝ) * (st ^ 2 : ℝ) + rl * dt))) =
        Complex.I * ((2 * st ^ 2 * dp1 + 2 * ct ^ 2 * dp2 - dp3 + dd : ℝ) : ℂ) := by
      have hsum : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
      have hc2 : (ct : ℂ) ^ 2 = 1 - (st : ℂ) ^ 2 := by linear_combination hsum
      have hedc_inv : edc = ed⁻¹ := eq_inv_of_mul_eq_one_right hd
      have hed_ne : ed ≠ 0 := Complex.exp_ne_zero _
      rw [hedc_inv]
      push_cast
      field_simp [hct_ne, hst_ne, hrl_ne, hed_ne]
      ring_nf
      try rw [show (ct : ℂ) ^ 4 = ((ct : ℂ) ^ 2) ^ 2 by ring]
      rw [hc2]
      ring
    exact hval.trans (by
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero,
          zero_add] <;>
        ring)
  have hc2s : (1 : ℂ) - (ct : ℂ) ^ 2 = (st : ℂ) ^ 2 := by
    rw [hct2, hst2]; push_cast; ring
  ext i
  match i with
  | 0 =>
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hkill0, hkill1, hkill2, hfactor]
    have h0 := he0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    dsimp only at h0
    refine (Eq.trans ?_ h0).trans (by
      apply Complex.ext <;> simp [div_eq_mul_inv, hct2r, hst2r, rl] <;> ring)
    push_cast
    rw [← hct2, hc2s]
    ring
  | 1 =>
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hkill0, hkill1, hkill2, hfactor]
    have h1' := he1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    dsimp only at h1'
    refine (Eq.trans ?_ h1').trans (by push_cast; ring)
    push_cast
    rw [← hct2, hc2s]
    ring
  | 2 =>
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hkill0, hkill1, hkill2,
      ← neg_mul, hfactorD]
    have h2' := he2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    dsimp only at h2'
    refine (Eq.trans ?_ h2').trans (by
      apply Complex.ext <;> simp [hct2r, hst2r] <;> ring)
    push_cast
    rw [← hct2, hc2s]
    simp only [neg_mul, show Complex.exp (-(Complex.I * (x 4 : ℂ))) = (Complex.exp (Complex.I * (x 4 : ℂ)))⁻¹ from Complex.exp_neg _,
      show Complex.exp (-Complex.I * (x 4 : ℂ)) = (Complex.exp (Complex.I * (x 4 : ℂ)))⁻¹ by rw [neg_mul, Complex.exp_neg],
      show Complex.exp (-(Complex.I * (x 5 : ℂ))) = edc by simp only [edc, neg_mul],
      show Complex.exp (-Complex.I * (x 5 : ℂ)) = edc from rfl]
    simp only [show Real.sqrt (x 0) = rl from rfl, show Real.sqrt (x 1) = ct from rfl,
      show Real.sqrt (1 - x 1) = st from rfl, show Complex.exp (Complex.I * (x 5 : ℂ)) = ed from rfl]
    field_simp [Complex.exp_ne_zero (Complex.I * (x 4 : ℂ)), hct_ne, hst_ne, hrl_ne]
  | 3 =>
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.cons_val, Matrix.head_cons, hkill0, hkill1, hkill2, hk0, hk1,
      show Real.sqrt (x 1) = ct from rfl, show Real.sqrt (1 - x 1) = st from rfl,
      show Real.sqrt (1 - x 0) = r from rfl]
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_rn
    have hcsC : (ct : ℂ) ^ 2 = 1 - (st : ℂ) ^ 2 := by
      have : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
      linear_combination this
    refine Eq.trans (b := ((-v 0 / (2 * r) : ℝ) : ℂ) +
        Complex.I * ((r * (ct ^ 2 * v 2 + st ^ 2 * v 3) : ℝ) : ℂ)) ?_ ?_
    · push_cast; field_simp [hct_ne, hst_ne, hr_ne]
      rw [hcsC]; ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, one_mul, mul_zero, sub_zero, add_zero, hct2r, hst2r,
          show (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv r).symm]
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, one_mul, mul_zero, add_zero, hct2r, hst2r]
        ring
  | 4 =>
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_rn
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.cons_val, Matrix.head_cons, hkill0, hkill1, hkill2, hk0, hk1,
      show Real.sqrt (x 1) = ct from rfl, show Real.sqrt (1 - x 1) = st from rfl,
      show Real.sqrt (1 - x 0) = r from rfl]
    refine Eq.trans (b := ((-r * v 1 / (2 * ct * st) : ℝ) : ℂ) +
        Complex.I * ((r * (ct * st * (v 3 - v 2)) : ℝ) : ℂ)) ?_ ?_
    · have hcsC : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : ct ^ 2 + st ^ 2 = 1)
      push_cast; field_simp [hct_ne, hst_ne, hr_ne]
      rw [show (ct : ℂ) ^ 2 = 1 - (st : ℂ) ^ 2 by linear_combination hcsC]; ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.neg_re, Complex.neg_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero,
          show (ct : ℂ)⁻¹ = ((ct⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv ct).symm,
          show (st : ℂ)⁻¹ = ((st⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv st).symm]
        field_simp [hct_rn, hst_rn]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.neg_re, Complex.neg_im, zero_mul, one_mul, mul_zero, add_zero,
          show (ct : ℂ)⁻¹ = ((ct⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv ct).symm,
          show (st : ℂ)⁻¹ = ((st⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv st).symm]
        ring
  | 5 =>
    simp only [Q_inv, J_sym, B_map, C_mat, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_fin_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      hkill0, hkill1, hkill2, hk3, show Real.sqrt (x 0) = rl from rfl]
    refine Eq.trans (b := ((v 0 / (2 * rl) : ℝ) : ℂ) + Complex.I * ((rl * v 4 : ℝ) : ℂ)) ?_ ?_
    · push_cast; field_simp [hrl_ne]
      try rw [show Complex.exp (-Complex.I * (x 4 : ℂ)) * Complex.exp (Complex.I * (x 4 : ℂ)) = 1 from h3c]
      try ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, one_mul, mul_zero, sub_zero, add_zero,
          show (rl : ℂ)⁻¹ = ((rl⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv rl).symm]
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, one_mul, mul_zero, add_zero,
          show (rl : ℂ)⁻¹ = ((rl⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv rl).symm]
        ring
private lemma Q_inv_J_sym_eq {x : Fin 6 → ℝ} (hx : x ∈ Ω) (v : Fin 6 → ℝ) :
    Q_inv x (J_sym x v) = B_map x ((C_mat x).mulVec v) :=
  Q_inv_J_sym_eq_gen hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 v

-- ===== sec4d5_510446.lean =====
/-! ### Section 4d: Shifted charts, null set of `{uvw = 0}`, invariance of `ν`, and Takagi Tonelli -/

private noncomputable def shift4 (c : Fin 4 → Bool) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1,
    x 2 + if c 0 then Real.pi else 0,
    x 3 + if c 1 then Real.pi else 0,
    x 4 + if c 2 then Real.pi else 0,
    x 5 + if c 3 then Real.pi else 0]

private def sgnB (b : Bool) : ℂ := if b then -1 else 1

private lemma cexp_add_bool_pi (θ : ℝ) (b : Bool) :
    Complex.exp (Complex.I * ((θ + if b then Real.pi else 0 : ℝ) : ℂ)) =
      sgnB b * Complex.exp (Complex.I * (θ : ℂ)) := by
  cases b
  · simp [sgnB]
  · simp only [↓reduceIte, sgnB]
    rw [show Complex.I * ((θ + Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

private lemma cexp_neg_add_bool_pi (θ : ℝ) (b : Bool) :
    Complex.exp (-Complex.I * ((θ + if b then Real.pi else 0 : ℝ) : ℂ)) =
      sgnB b * Complex.exp (-Complex.I * (θ : ℂ)) := by
  cases b
  · simp [sgnB]
  · simp only [↓reduceIte, sgnB]
    rw [show -Complex.I * ((θ + Real.pi : ℝ) : ℂ) = -Complex.I * (θ : ℂ) - Real.pi * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring

private lemma sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by
  cases b <;> simp [sgnB]

private def unphase (c : Fin 4 → Bool) (z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let s1 := sgnB (c 0); let s2 := sgnB (c 1); let s3 := sgnB (c 2)
  ![s3 * z 0, s1 * s2 * s3 * z 1, s3 * z 2, s1 * z 3, s2 * z 4, s3 * z 5]

private lemma unphase_symVec_shift4 (c : Fin 4 → Bool) (x : Fin 6 → ℝ) :
    unphase c (symVec (shift4 c x)) =
      symVec ![x 0, x 1, x 2, x 3, x 4, x 5 + if c 3 then Real.pi else 0] := by
  have hs0 := sgnB_mul_self (c 0)
  have hs1 := sgnB_mul_self (c 1)
  have hs2 := sgnB_mul_self (c 2)
  have hsq : ∀ b : Bool, sgnB b ^ 2 = 1 := fun b => by cases b <;> simp [sgnB]
  ext i; match i with
  | 0 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi, cexp_neg_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]
  | 1 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi, cexp_add_bool_pi, cexp_neg_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]
  | 2 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi, cexp_neg_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]
  | 3 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]
  | 4 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]
  | 5 =>
    simp only [unphase, symVec, shift4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    rw [cexp_add_bool_pi]
    ring_nf; simp only [hsq, one_mul, mul_one]

private lemma unphase_mem_unitary (c : Fin 4 → Bool) {z : Fin 6 → ℂ}
    (hU : toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    toMat (unphase c z) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  let D : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![sgnB (c 0) * sgnB (c 2), sgnB (c 1) * sgnB (c 2), 1]
  have hs0 : sgnB (c 0) * star (sgnB (c 0)) = 1 := by cases c 0 <;> simp [sgnB]
  have hs1 : sgnB (c 1) * star (sgnB (c 1)) = 1 := by cases c 1 <;> simp [sgnB]
  have hs2 : sgnB (c 2) * star (sgnB (c 2)) = 1 := by cases c 2 <;> simp [sgnB]
  have hD : D * star D = 1 := by
    have hs0' : sgnB (c 0) * starRingEnd ℂ (sgnB (c 0)) = 1 := by rw [← Complex.star_def]; exact hs0
    have hs1' : sgnB (c 1) * starRingEnd ℂ (sgnB (c 1)) = 1 := by rw [← Complex.star_def]; exact hs1
    ext i j; match i, j with
    | 0, 0 =>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      cases c 0 <;> cases c 2 <;> simp [sgnB]
    | 1, 1 =>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      cases c 1 <;> cases c 2 <;> simp [sgnB]
    | 2, 2 => simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hDs : star D = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] <;>
      cases c 0 <;> cases c 1 <;> cases c 2 <;> simp [sgnB]
  have hsq : ∀ b : Bool, sgnB b ^ 2 = 1 := fun b => by cases b <;> simp [sgnB]
  have heq : toMat (unphase c z) = sgnB (c 2) • (D * toMat z * D) := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [toMat, Matrix.of_apply, unphase, D, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
      cases c 0 <;> cases c 1 <;> cases c 2 <;> simp [sgnB] <;> ring
  rw [Matrix.mem_unitaryGroup_iff, heq, star_smul, star_mul, star_mul, hDs]
  have hUU : toMat z * star (toMat z) = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hDD : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three] <;>
      cases c 0 <;> cases c 1 <;> cases c 2 <;> simp [sgnB]
  calc (sgnB (c 2) • (D * toMat z * D)) * (star (sgnB (c 2)) • (D * (star (toMat z) * D)))
      = (sgnB (c 2) * star (sgnB (c 2))) • (D * toMat z * (D * D) * star (toMat z) * D) := by
          rw [smul_mul_smul_comm]; simp only [Matrix.mul_assoc]
    _ = (1 : ℂ) • (D * (toMat z * star (toMat z)) * D) := by
          rw [hs2, hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [one_smul, hUU, Matrix.mul_one, hDD]

private noncomputable def invU_c (c : Fin 4 → Bool) (z : Fin 6 → ℂ) : Fin 6 → ℝ :=
  let u := unphase c z
  let lam := ‖u 5‖ ^ 2
  let t := ‖u 3‖ ^ 2 / (1 - lam)
  ![lam, t, Complex.arg (u 3), Complex.arg (u 4), Complex.arg (u 5),
    Complex.arg (sgnB (c 3) * zDelta u)]

private def UGood_c (c : Fin 4 → Bool) : Set (Fin 6 → ℂ) :=
  let u := unphase c
  {z | 0 < ‖u z 5‖ ^ 2 ∧ ‖u z 5‖ ^ 2 < 1 ∧ 0 < ‖u z 3‖ ^ 2 ∧ ‖u z 3‖ ^ 2 < 1 - ‖u z 5‖ ^ 2 ∧
       u z 3 ∈ Complex.slitPlane ∧ u z 4 ∈ Complex.slitPlane ∧ u z 5 ∈ Complex.slitPlane ∧
       sgnB (c 3) * zDelta (u z) ∈ Complex.slitPlane}

private lemma unphase_invol (c : Fin 4 → Bool) (z : Fin 6 → ℂ) :
    unphase c (unphase c z) = z := by
  have h0 := sgnB_mul_self (c 0)
  have h1 := sgnB_mul_self (c 1)
  have h2 := sgnB_mul_self (c 2)
  ext i; fin_cases i <;> simp [unphase, h0, h1, h2] <;>
    first | (rw [← mul_assoc, h2, one_mul]) | (rw [← mul_assoc, h0, one_mul]) |
      (rw [← mul_assoc, h1, one_mul]) |
      (calc _ = (sgnB (c 0) * sgnB (c 0)) * (sgnB (c 1) * sgnB (c 1)) * (sgnB (c 2) * sgnB (c 2)) * z 1 := by ring
            _ = z 1 := by rw [h0, h1, h2]; ring)

private lemma zDelta_unphase_eq (c : Fin 4 → Bool) {z : Fin 6 → ℂ} (hz : z ∈ UGood_c c) :
    ∃ x ∈ Ω, shift4 c x = shift4 c (invU_c c z) ∧
      (toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ → symVec (shift4 c (invU_c c z)) = z) := by
  refine ⟨invU_c c z, ?_, rfl, ?_⟩
  · obtain ⟨h0l, h0r, h1l, h1r, h3s, h4s, h5s, hds⟩ := hz
    have harg : ∀ w ∈ Complex.slitPlane, -Real.pi < Complex.arg w ∧ Complex.arg w < Real.pi := by
      intro w hw
      refine ⟨Complex.neg_pi_lt_arg w, lt_of_le_of_ne (Complex.arg_le_pi w) (fun h => ?_)⟩
      have := Complex.arg_eq_pi_iff.mp h
      rw [Complex.mem_slitPlane_iff] at hw
      rcases hw with hr | hi
      · linarith [this.1]
      · exact hi this.2
    have h1 := harg _ h3s; have h2 := harg _ h4s; have h3 := harg _ h5s; have h4 := harg _ hds
    exact ⟨h0l, h0r, div_pos h1l (by linarith), (div_lt_one (by linarith)).mpr h1r,
      h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩
  · intro hU
    set u := unphase c z
    have huU : toMat u ∈ Matrix.unitaryGroup (Fin 3) ℂ := unphase_mem_unitary c hU
    obtain ⟨h0l, h0r, h1l, h1r, h3s, h4s, h5s, hds⟩ := hz
    -- Compare symVec (shift4 c (invU_c c z)) with z by applying unphase c
    apply (show Function.Injective (unphase c) from fun a b hab => by
      have := congrArg (unphase c) hab; rwa [unphase_invol, unphase_invol] at this)
    rw [unphase_symVec_shift4]
    have heq_ed : Complex.exp (Complex.I * ((Complex.arg (sgnB (c 3) * zDelta u) +
        if c 3 then Real.pi else 0 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Complex.arg (zDelta u) : ℂ)) := by
      rw [cexp_add_bool_pi]
      have harg_s : ∀ v : ℂ, v ≠ 0 →
          sgnB (c 3) * Complex.exp (Complex.I * (Complex.arg (sgnB (c 3) * v) : ℂ)) =
            Complex.exp (Complex.I * (Complex.arg v : ℂ)) := fun v hv => by
        have hnv : ‖sgnB (c 3) * v‖ = ‖v‖ := by cases c 3 <;> simp [sgnB]
        have h1 := Complex.norm_mul_exp_arg_mul_I (sgnB (c 3) * v)
        have h2 := Complex.norm_mul_exp_arg_mul_I v
        rw [hnv] at h1
        have hmul : sgnB (c 3) * (‖v‖ * Complex.exp (Complex.I * (Complex.arg (sgnB (c 3) * v) : ℂ))) =
            ‖v‖ * Complex.exp (Complex.I * (Complex.arg v : ℂ)) := by
          rw [mul_comm Complex.I, mul_comm Complex.I, h1, h2]
          cases c 3 <;> simp [sgnB]
        have hvn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
        apply mul_left_cancel₀ hvn
        linear_combination hmul
      apply harg_s
      intro h0; rw [h0, mul_zero] at hds; exact Complex.slitPlane_ne_zero hds rfl
    have hsym_eq : symVec ![invU_c c z 0, invU_c c z 1, invU_c c z 2, invU_c c z 3, invU_c c z 4,
        invU_c c z 5 + if c 3 then Real.pi else 0] = symVec (invU u) := by
      dsimp only [u] at heq_ed
      ext i; match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        dsimp only [symVec, invU_c, invU, u]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, heq_ed]
    -- Wait: u might have zDelta u = -1 (if c 3 = true), so generalize symVec_invU with neg case!
    rw [hsym_eq]
    exact (symVec_invU_core huU h0l h0r h1l h1r).1

private lemma exists_UGood_c_of_UStar {z : Fin 6 → ℂ}
    (hU : toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (h3 : z 3 ≠ 0) (h4 : z 4 ≠ 0) (h5 : z 5 ≠ 0) :
    ∃ c : Fin 4 → Bool, z ∈ UGood_c c := by
  have hslit_or_neg : ∀ w : ℂ, w ≠ 0 → ∃ b : Bool, sgnB b * w ∈ Complex.slitPlane := by
    intro w hw
    by_cases h : w ∈ Complex.slitPlane
    · exact ⟨false, by simpa [sgnB] using h⟩
    · refine ⟨true, ?_⟩
      simp only [sgnB, ↓reduceIte, neg_mul, one_mul, Complex.mem_slitPlane_iff]
      rw [Complex.mem_slitPlane_iff] at h
      push_neg at h
      left; simp only [Complex.neg_re, neg_pos]
      rcases lt_or_eq_of_le h.1 with hlt | heq
      · exact hlt
      · exfalso; exact hw (Complex.ext heq h.2)
  obtain ⟨b0, hb0⟩ := hslit_or_neg (z 3) h3
  obtain ⟨b1, hb1⟩ := hslit_or_neg (z 4) h4
  obtain ⟨b2, hb2⟩ := hslit_or_neg (z 5) h5
  let c0 : Fin 4 → Bool := ![b0, b1, b2, false]
  let u := unphase c0 z
  have hcol : ‖z 3‖ ^ 2 + ‖z 4‖ ^ 2 + ‖z 5‖ ^ 2 = 1 := by
    simpa [toMat, Matrix.of_apply] using unitary3_col2_normSq hU
  have hnu : ‖u 3‖ = ‖z 3‖ := by cases b0 <;> simp [u, unphase, c0, sgnB]
  have hnv : ‖u 4‖ = ‖z 4‖ := by cases b1 <;> simp [u, unphase, c0, sgnB]
  have hnw : ‖u 5‖ = ‖z 5‖ := by cases b2 <;> simp [u, unphase, c0, sgnB]
  have h0l : 0 < ‖u 5‖ ^ 2 := by rw [hnw]; exact sq_pos_of_pos (norm_pos_iff.mpr h5)
  have h1l : 0 < ‖u 3‖ ^ 2 := by rw [hnu]; exact sq_pos_of_pos (norm_pos_iff.mpr h3)
  have h1v : 0 < ‖u 4‖ ^ 2 := by rw [hnv]; exact sq_pos_of_pos (norm_pos_iff.mpr h4)
  have h0r : ‖u 5‖ ^ 2 < 1 := by rw [hnw]; nlinarith [norm_nonneg (z 3), norm_nonneg (z 4)]
  have h1r : ‖u 3‖ ^ 2 < 1 - ‖u 5‖ ^ 2 := by rw [hnu, hnw]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h4)]
  have huU : toMat u ∈ Matrix.unitaryGroup (Fin 3) ℂ := unphase_mem_unitary c0 hU
  have hzd_ne : zDelta u ≠ 0 := by
    have hnorm := (symVec_invU_core huU h0l h0r h1l h1r).2
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨b3, hb3⟩ := hslit_or_neg (zDelta u) hzd_ne
  refine ⟨![b0, b1, b2, b3], ?_⟩
  have hu_eq : unphase ![b0, b1, b2, b3] z = u := rfl
  simp only [UGood_c, hu_eq, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val,
    Matrix.head_cons]
  exact ⟨h0l, h0r, h1l, h1r, hb0, hb1, hb2, hb3⟩

-- ===== sec4e_glue_510446.lean =====
/-! ### Section 4e: Null set `{uvw = 0}`, invariance of `ν`, Takagi Tonelli, and `T` CDF -/

private lemma volume_Ioo_cexp_eq_zero {a b : ℂ} (ha : a ≠ 0) :
    volume {θ ∈ Ioo (-Real.pi) Real.pi | a * Complex.exp (Complex.I * (θ : ℂ)) + b = 0} = 0 := by
  have hsub : Set.Subsingleton
      {θ ∈ Ioo (-Real.pi) Real.pi | a * Complex.exp (Complex.I * (θ : ℂ)) + b = 0} := by
    intro θ1 h1 θ2 h2
    have heq : Complex.exp (Complex.I * (θ1 : ℂ)) = Complex.exp (Complex.I * (θ2 : ℂ)) :=
      mul_left_cancel₀ ha (by linear_combination h1.2 - h2.2)
    have h1a := (norm_mul_cexp_slit zero_lt_one h1.1.1 h1.1.2).2
    have h2a := (norm_mul_cexp_slit zero_lt_one h2.1.1 h2.1.2).2
    simp only [Complex.ofReal_one, one_mul] at h1a h2a
    rw [← h1a, ← h2a, heq]
  exact hsub.measure_zero _

private lemma volume_Ioo_cexp_neg_eq_zero {a b : ℂ} (ha : a ≠ 0) :
    volume {θ ∈ Ioo (-Real.pi) Real.pi | a * Complex.exp (-Complex.I * (θ : ℂ)) + b = 0} = 0 := by
  have hsub : Set.Subsingleton
      {θ ∈ Ioo (-Real.pi) Real.pi | a * Complex.exp (-Complex.I * (θ : ℂ)) + b = 0} := by
    intro θ1 h1 θ2 h2
    have heq : Complex.exp (-Complex.I * (θ1 : ℂ)) = Complex.exp (-Complex.I * (θ2 : ℂ)) :=
      mul_left_cancel₀ ha (by linear_combination h1.2 - h2.2)
    have heq' : Complex.exp (Complex.I * ((-θ1 : ℝ) : ℂ)) = Complex.exp (Complex.I * ((-θ2 : ℝ) : ℂ)) := by
      simpa [mul_neg, neg_mul] using heq
    have h1a := (norm_mul_cexp_slit zero_lt_one (θ := -θ1) (by linarith [h1.1.2]) (by linarith [h1.1.1])).2
    have h2a := (norm_mul_cexp_slit zero_lt_one (θ := -θ2) (by linarith [h2.1.2]) (by linarith [h2.1.1])).2
    simp only [Complex.ofReal_one, one_mul] at h1a h2a
    have : -θ1 = -θ2 := by rw [← h1a, ← h2a, heq']
    linarith
  exact hsub.measure_zero _

private lemma volume_Ω_eq_zero_of_slice (k : Fin 6) {S : Set (Fin 6 → ℝ)} (hSm : MeasurableSet S)
    (hslice : ∀ x ∈ Ω,
      volume {t : ℝ | Function.update x k t ∈ Ω ∧ Function.update x k t ∈ S} = 0) :
    volume (Ω ∩ S) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) k
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) k
  have hmeas_pre : MeasurableSet (e.symm ⁻¹' (Ω ∩ S)) :=
    e.symm.measurable (isOpen_Ω.measurableSet.inter hSm)
  have hvol : volume (Ω ∩ S) = (volume.prod volume) (e.symm ⁻¹' (Ω ∩ S)) := by
    exact (hmp.symm.measure_preimage (isOpen_Ω.measurableSet.inter hSm).nullMeasurableSet).symm
  rw [hvol, Measure.prod_apply_symm hmeas_pre]
  have hzero : ∀ y : Fin 5 → ℝ, volume {t : ℝ | e.symm (t, y) ∈ Ω ∩ S} = 0 := by
    intro y
    by_cases hne : ∃ t0 : ℝ, e.symm (t0, y) ∈ Ω
    · obtain ⟨t0, ht0⟩ := hne
      have heq : {t : ℝ | e.symm (t, y) ∈ Ω ∩ S} =
          {t : ℝ | Function.update (e.symm (t0, y)) k t ∈ Ω ∧
                   Function.update (e.symm (t0, y)) k t ∈ S} := by
        ext t
        have hupd : Function.update (e.symm (t0, y)) k t = e.symm (t, y) := by
          ext i
          by_cases hi : i = k
          · subst hi; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [e, Function.update_of_ne hi, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp only [mem_setOf_eq, mem_inter_iff, hupd]
      rw [heq]; exact hslice _ ht0
    · push_neg at hne
      have : {t : ℝ | e.symm (t, y) ∈ Ω ∩ S} = ∅ := by
        ext t; simp [hne t]
      rw [this, measure_empty]
  have hsimp : ∀ y : Fin 5 → ℝ, (fun x : ℝ => (x, y)) ⁻¹' (e.symm ⁻¹' (Ω ∩ S)) = {t : ℝ | e.symm (t, y) ∈ Ω ∩ S} :=
    fun _ => rfl
  simp_rw [hsimp, hzero, lintegral_zero]

private lemma volume_Ω_shift_one (k : Fin 4) {g : (Fin 6 → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ x : Fin 6 → ℝ,
      g (Function.update x ⟨k.1 + 2, by omega⟩ (x ⟨k.1 + 2, by omega⟩ + 2 * Real.pi)) = g x) :
    ∫⁻ x in Ω, g (Function.update x ⟨k.1 + 2, by omega⟩ (x ⟨k.1 + 2, by omega⟩ + Real.pi)) =
      ∫⁻ x in Ω, g x := by
  let idx : Fin 6 := ⟨k.1 + 2, by omega⟩
  have h1d : ∀ h : ℝ → ℝ≥0∞, Measurable h → (∀ θ, h (θ + 2 * Real.pi) = h θ) →
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, h (θ + Real.pi) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, h θ := by
    intro h hhm hhp
    have hsplit : Ioo (-Real.pi) Real.pi =ᵐ[volume]
        (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi : Set ℝ) := by
      have : Ioo (-Real.pi) Real.pi \ (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) = {0} := by
        ext t; simp only [mem_diff, mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · intro ⟨⟨hl, hr⟩, hn⟩
          push_neg at hn
          by_contra ht0
          rcases lt_or_gt_of_ne ht0 with hlt | hgt
          · linarith [hn.1 hl]
          · linarith [hn.2 hgt]
        · rintro rfl; exact ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by simp⟩
      exact (ae_eq_set.mpr ⟨by rw [this]; simp, by
        have : (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) \ Ioo (-Real.pi) Real.pi = ∅ := by
          ext t; simp only [mem_diff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
          rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) hn
          · linarith [hn hl]
          · linarith [hn (by linarith)]
        rw [this]; simp⟩)
    have hdisj : Disjoint (Ioo (-Real.pi) 0) (Ioo 0 Real.pi) :=
      Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
    have hL : ∫⁻ θ in Ioo (-Real.pi) 0, h (θ + Real.pi) = ∫⁻ u in Ioo 0 Real.pi, h u := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) Real.pi
      have := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight Real.pi) h (Ioo 0 Real.pi)
      have hpre : (· + Real.pi) ⁻¹' Ioo 0 Real.pi = Ioo (-Real.pi) 0 := by
        ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simpa [hpre] using this
    have hR : ∫⁻ θ in Ioo 0 Real.pi, h (θ + Real.pi) = ∫⁻ u in Ioo (-Real.pi) 0, h u := by
      have heq_fn : ∀ θ, h (θ + Real.pi) = h (θ - Real.pi) := fun θ => by
        have := hhp (θ - Real.pi); simpa [show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] using this
      simp_rw [heq_fn]
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-Real.pi)
      have := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (-Real.pi)) h (Ioo (-Real.pi) 0)
      have hpre : (· + (-Real.pi)) ⁻¹' Ioo (-Real.pi) 0 = Ioo 0 Real.pi := by
        ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simpa [hpre, sub_eq_add_neg] using this
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj, hL, hR,
      add_comm, ← lintegral_union measurableSet_Ioo hdisj, ← setLIntegral_congr hsplit]
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) idx
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) idx
  have hΩ_iff : ∀ x : Fin 6 → ℝ, x ∈ Ω ↔
      (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 ∧
        ∀ j : Fin 4, -Real.pi < x ⟨j.1 + 2, by omega⟩ ∧ x ⟨j.1 + 2, by omega⟩ < Real.pi) := by
    intro x; simp only [Ω, mem_setOf_eq]
    constructor
    · rintro ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩
      refine ⟨h0l, h0r, h1l, h1r, fun j => ?_⟩
      match j with
      | 0 => exact ⟨h2l, h2r⟩ | 1 => exact ⟨h3l, h3r⟩ | 2 => exact ⟨h4l, h4r⟩ | 3 => exact ⟨h5l, h5r⟩
    · rintro ⟨h0l, h0r, h1l, h1r, hj⟩
      exact ⟨h0l, h0r, h1l, h1r, (hj 0).1, (hj 0).2, (hj 1).1, (hj 1).2,
        (hj 2).1, (hj 2).2, (hj 3).1, (hj 3).2⟩
  have hsplit_Ω : ∀ (f : (Fin 6 → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x in Ω, f x = ∫⁻ y : Fin 5 → ℝ, ∫⁻ t in Ioo (-Real.pi) Real.pi,
        if e.symm (t, y) ∈ Ω then f (e.symm (t, y)) else 0 := by
    intro f hf
    rw [← lintegral_indicator isOpen_Ω.measurableSet,
      ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    change ∫⁻ z : ℝ × (Fin 5 → ℝ), (Ω.indicator f ∘ e.symm) z ∂(volume.prod volume) = _
    rw [lintegral_prod_symm _ ((hf.indicator isOpen_Ω.measurableSet).comp e.symm.measurable).aemeasurable]
    congr 1; ext y
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo (-Real.pi) Real.pi
    · simp [ht, Set.indicator]
    · have hnot : e.symm (t, y) ∉ Ω := fun h => ht (by
        have hcoord : e.symm (t, y) idx = t := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hk := ((hΩ_iff _).mp h).2.2.2.2 k
        dsimp only [idx] at hcoord; rwa [hcoord] at hk)
      simp [ht, hnot]
  rw [hsplit_Ω (fun x => g (Function.update x idx (x idx + Real.pi))) (hg.comp (by fun_prop)),
    hsplit_Ω g hg]
  congr 1; ext y
  have hupd_e : ∀ a b : ℝ, Function.update (e.symm (a, y)) idx b = e.symm (b, y) := by
    intro a b; ext i; by_cases hi : i = idx
    · subst hi; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [e, Function.update_of_ne hi, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmem_iff : ∀ t : ℝ, (e.symm (t, y) ∈ Ω) ↔
      (t ∈ Ioo (-Real.pi) Real.pi ∧ e.symm (0, y) ∈ Ω) := by
    intro t
    have hval : e.symm (t, y) = Function.update (e.symm (0, y)) idx t := (hupd_e 0 t).symm
    have hne0 : (0 : Fin 6) ≠ idx := by
      intro h; have := congrArg Fin.val h; simp [idx] at this
    have hne1 : (1 : Fin 6) ≠ idx := by
      intro h; have := congrArg Fin.val h; simp [idx] at this
    rw [hval, hΩ_iff, hΩ_iff]
    simp only [Function.update_of_ne hne0, Function.update_of_ne hne1]
    constructor
    · rintro ⟨h0l, h0r, h1l, h1r, hj⟩
      refine ⟨?_, h0l, h0r, h1l, h1r, fun j => ?_⟩
      · have := hj k; simpa [idx] using this
      · by_cases hjk : j = k
        · subst hjk
          have h0c : e.symm (0, y) idx = 0 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [show (⟨j.1 + 2, by omega⟩ : Fin 6) = idx from rfl, h0c]
          exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
        · have hne : (⟨j.1 + 2, by omega⟩ : Fin 6) ≠ idx := by
            intro h; apply hjk; apply Fin.ext; have := congrArg Fin.val h; dsimp only [idx] at this; omega
          simpa [Function.update_of_ne hne] using hj j
    · rintro ⟨ht, h0l, h0r, h1l, h1r, hj⟩
      refine ⟨h0l, h0r, h1l, h1r, fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk; simpa [idx] using ht
      · have hne : (⟨j.1 + 2, by omega⟩ : Fin 6) ≠ idx := by
          intro h; apply hjk; apply Fin.ext; have := congrArg Fin.val h; dsimp only [idx] at this; omega
        simpa [Function.update_of_ne hne] using hj j
  by_cases hy : e.symm (0, y) ∈ Ω
  · have hcoord : ∀ a : ℝ, e.symm (a, y) idx = a := fun a => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hstep := h1d (fun θ => g (e.symm (θ, y)))
      (hg.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
      (fun θ => by
        have hp := hper (e.symm (θ, y))
        change g (Function.update (e.symm (θ, y)) idx (e.symm (θ, y) idx + 2 * Real.pi)) = g (e.symm (θ, y)) at hp
        rw [hcoord θ, hupd_e θ (θ + 2 * Real.pi)] at hp
        exact hp)
    refine (setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)).trans
      (hstep.trans (setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)))
    · rw [if_pos ((hmem_iff t).mpr ⟨ht, hy⟩), hcoord t, hupd_e t (t + Real.pi)]
    · rw [if_pos ((hmem_iff t).mpr ⟨ht, hy⟩)]
  · have : ∀ t, ¬(e.symm (t, y) ∈ Ω) := fun t h => hy ((hmem_iff t).mp h).2
    simp [this]

-- ===== sec4f_main_510446.lean =====
/-! ### Section 4f: `U(3)`-invariance of `ν`, Takagi Tonelli, and final theorem `OMA.solution` -/

private lemma volume_Ω_LW_entry_zero {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i : Fin 3) :
    volume {x ∈ Ω | (W * toMat (symVec x) * W.transpose) i 2 = 0} = 0 := by
  let e0 : (Fin 6 → ℝ) → Fin 3 → ℂ := fun x =>
    ![(Real.sqrt (x 1) : ℂ) * Complex.exp (Complex.I * (x 2 : ℂ)),
      (Real.sqrt (1 - x 1) : ℂ) * Complex.exp (Complex.I * (x 3 : ℂ)), 0]
  let e1v : (Fin 6 → ℝ) → Fin 3 → ℂ := fun x =>
    ![-((Real.sqrt (1 - x 1) : ℂ) * Complex.exp (-Complex.I * (x 3 : ℂ))),
      (Real.sqrt (x 1) : ℂ) * Complex.exp (-Complex.I * (x 2 : ℂ)), 0]
  let e2v : Fin 3 → ℂ := ![0, 0, 1]
  have hmat_decomp : ∀ x : Fin 6 → ℝ, 0 ≤ x 1 → x 1 ≤ 1 → ∀ a b : Fin 3,
      toMat (symVec x) a b =
        Complex.exp (Complex.I * (x 5 : ℂ)) *
          (Complex.exp (Complex.I * ((2 * x 2 + 2 * x 3 - x 4 : ℝ) : ℂ)) * e1v x a * e1v x b) -
        (Real.sqrt (x 0) : ℂ) * Complex.exp (-Complex.I * (x 4 : ℂ)) * e0 x a * e0 x b +
        (Real.sqrt (1 - x 0) : ℂ) * (e0 x a * e2v b + e2v a * e0 x b) +
        (Real.sqrt (x 0) : ℂ) * Complex.exp (Complex.I * (x 4 : ℂ)) * e2v a * e2v b := by
    intro x h1l h1r a b
    have h1 := cexp_mul_neg (x 2); have h2 := cexp_mul_neg (x 3)
    have h1p : Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (x 2 : ℂ)) ^ 2 = 1 := by
      rw [← mul_pow, h1]; norm_num
    have h2p : Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2 * Complex.exp (-Complex.I * (x 3 : ℂ)) ^ 2 = 1 := by
      rw [← mul_pow, h2]; norm_num
    have hct2 : (Real.sqrt (x 1) : ℂ) ^ 2 = (x 1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1l]
    have hst2 : (Real.sqrt (1 - x 1) : ℂ) ^ 2 = ((1 - x 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    have hsplit : Complex.exp (Complex.I * ((2 * x 2 + 2 * x 3 - x 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2 * Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2 *
          Complex.exp (-Complex.I * (x 4 : ℂ)) := by
      simp only [pow_two, ← Complex.exp_add]; congr 1; push_cast; ring
    match a, b with
    | 0, 0 =>
      simp only [toMat, Matrix.of_apply, symVec, e0, e1v, e2v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hsplit,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul]
      rw [← hct2, ← hst2]
      linear_combination -(Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2 *
        Complex.exp (-Complex.I * (x 4 : ℂ)) * Complex.exp (Complex.I * (x 5 : ℂ)) *
        (Real.sqrt (1 - x 1) : ℂ) ^ 2) * h2p
    | 0, 1 | 1, 0 =>
      simp only [toMat, Matrix.of_apply, symVec, e0, e1v, e2v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hsplit,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul]
      have h12 : (Complex.exp (Complex.I * (x 2 : ℂ)) * Complex.exp (-Complex.I * (x 2 : ℂ))) *
          (Complex.exp (Complex.I * (x 3 : ℂ)) * Complex.exp (-Complex.I * (x 3 : ℂ))) = 1 := by
        rw [h1, h2, one_mul]
      linear_combination (Complex.exp (Complex.I * (x 2 : ℂ)) *
        Complex.exp (Complex.I * (x 3 : ℂ)) * Complex.exp (-Complex.I * (x 4 : ℂ)) *
        Complex.exp (Complex.I * (x 5 : ℂ)) * (Real.sqrt (x 1) : ℂ) *
        (Real.sqrt (1 - x 1) : ℂ)) * h12
    | 1, 1 =>
      simp only [toMat, Matrix.of_apply, symVec, e0, e1v, e2v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hsplit,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul]
      rw [← hct2, ← hst2]
      linear_combination -(Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2 *
        Complex.exp (-Complex.I * (x 4 : ℂ)) * Complex.exp (Complex.I * (x 5 : ℂ)) *
        (Real.sqrt (x 1) : ℂ) ^ 2) * h1p
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 2, 2 =>
      simp only [toMat, Matrix.of_apply, symVec, e0, e1v, e2v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons, hsplit,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul]
      try ring
  have hentry : ∀ x : Fin 6 → ℝ, 0 ≤ x 1 → x 1 ≤ 1 →
      (W * toMat (symVec x) * W.transpose) i 2 =
        Complex.exp (Complex.I * (x 5 : ℂ)) *
          (Complex.exp (Complex.I * ((2 * x 2 + 2 * x 3 - x 4 : ℝ) : ℂ)) *
            W.mulVec (e1v x) i * W.mulVec (e1v x) 2) +
        (-(Real.sqrt (x 0) : ℂ) * Complex.exp (-Complex.I * (x 4 : ℂ)) *
            W.mulVec (e0 x) i * W.mulVec (e0 x) 2 +
          (Real.sqrt (1 - x 0) : ℂ) * (W.mulVec (e0 x) i * W 2 2 + W i 2 * W.mulVec (e0 x) 2) +
          (Real.sqrt (x 0) : ℂ) * Complex.exp (Complex.I * (x 4 : ℂ)) * W i 2 * W 2 2) := by
    intro x h1l h1r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, hmat_decomp x h1l h1r, e2v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons]
    ring
  let M : (Fin 6 → ℝ) → ℂ := fun x => (W * toMat (symVec x) * W.transpose) i 2
  have hM_cont : Continuous M := by
    have hsym_cont : Continuous symVec := by
      rw [continuous_pi_iff]; intro k; fin_cases k <;> simp only [symVec] <;> fun_prop
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, toMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    fun_prop
  have he1v_cont : ∀ j : Fin 3, Continuous (fun x => W.mulVec (e1v x) j) := fun j => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    fun_prop
  let S1 : Set (Fin 6 → ℝ) := {x | M x = 0 ∧ W.mulVec (e1v x) i ≠ 0 ∧ W.mulVec (e1v x) 2 ≠ 0}
  let S2 : Set (Fin 6 → ℝ) := {x | M x = 0 ∧ W.mulVec (e1v x) i = 0}
  let S3 : Set (Fin 6 → ℝ) := {x | M x = 0 ∧ W.mulVec (e1v x) 2 = 0}
  have hsub : {x ∈ Ω | M x = 0} ⊆ (Ω ∩ S1) ∪ (Ω ∩ S2) ∪ (Ω ∩ S3) := by
    intro x ⟨hx, hMx⟩
    by_cases hi : W.mulVec (e1v x) i = 0
    · left; right; exact ⟨hx, hMx, hi⟩
    · by_cases h2 : W.mulVec (e1v x) 2 = 0
      · right; exact ⟨hx, hMx, h2⟩
      · left; left; exact ⟨hx, hMx, hi, h2⟩
  have hS1_zero : volume (Ω ∩ S1) = 0 := by
    refine volume_Ω_eq_zero_of_slice 5
      ((isClosed_eq hM_cont continuous_const).measurableSet.inter
        ((isOpen_ne_fun (he1v_cont i) continuous_const).measurableSet.inter
          (isOpen_ne_fun (he1v_cont 2) continuous_const).measurableSet)) ?_
    intro x hx
    have hcoeff : ∀ t : ℝ,
        M (Function.update x 5 t) =
          (Complex.exp (Complex.I * ((2 * x 2 + 2 * x 3 - x 4 : ℝ) : ℂ)) *
            W.mulVec (e1v x) i * W.mulVec (e1v x) 2) * Complex.exp (Complex.I * (t : ℂ)) +
          (-(Real.sqrt (x 0) : ℂ) * Complex.exp (-Complex.I * (x 4 : ℂ)) *
              W.mulVec (e0 x) i * W.mulVec (e0 x) 2 +
            (Real.sqrt (1 - x 0) : ℂ) * (W.mulVec (e0 x) i * W 2 2 + W i 2 * W.mulVec (e0 x) 2) +
            (Real.sqrt (x 0) : ℂ) * Complex.exp (Complex.I * (x 4 : ℂ)) * W i 2 * W 2 2) := by
      intro t
      have he0u : e0 (Function.update x 5 t) = e0 x := by ext j; fin_cases j <;> simp [e0]
      have he1u : e1v (Function.update x 5 t) = e1v x := by ext j; fin_cases j <;> simp [e1v]
      simp only [M, hentry (Function.update x 5 t) (by simpa using hx.2.2.1.le) (by simpa using hx.2.2.2.1.le),
        he0u, he1u, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
        Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5)]
      ring
    by_cases hA : W.mulVec (e1v x) i ≠ 0 ∧ W.mulVec (e1v x) 2 ≠ 0
    · have ha_ne : Complex.exp (Complex.I * ((2 * x 2 + 2 * x 3 - x 4 : ℝ) : ℂ)) *
          W.mulVec (e1v x) i * W.mulVec (e1v x) 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hA.1) hA.2
      refine measure_mono_null (fun t ⟨htΩ, htM, _⟩ => ?_)
        (volume_Ioo_cexp_eq_zero
          (b := -(Real.sqrt (x 0) : ℂ) * Complex.exp (-Complex.I * (x 4 : ℂ)) * W.mulVec (e0 x) i * W.mulVec (e0 x) 2 +
            (Real.sqrt (1 - x 0) : ℂ) * (W.mulVec (e0 x) i * W 2 2 + W i 2 * W.mulVec (e0 x) 2) +
            (Real.sqrt (x 0) : ℂ) * Complex.exp (Complex.I * (x 4 : ℂ)) * W i 2 * W 2 2) ha_ne)
      exact ⟨⟨htΩ.2.2.2.2.2.2.2.2.2.2.1, htΩ.2.2.2.2.2.2.2.2.2.2.2⟩, by rwa [← hcoeff t]⟩
    · have : {t : ℝ | Function.update x 5 t ∈ Ω ∧ Function.update x 5 t ∈ S1} = ∅ := by
        ext t; simp only [S1, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ _ h1 h2
        have he1u : e1v (Function.update x 5 t) = e1v x := by ext j; fin_cases j <;> simp [e1v]
        rw [he1u] at h1 h2; exact hA ⟨h1, h2⟩
      rw [this, measure_empty]
  -- Helper for S2 and S3: for any j ∈ {i, 2}, volume {x ∈ Ω | M x = 0 ∧ W.mulVec (e1v x) j = 0} = 0
  have hrow_zero : ∀ j : Fin 3, (j = i ∨ j = 2) →
      volume (Ω ∩ {x | M x = 0 ∧ W.mulVec (e1v x) j = 0}) = 0 := by
    intro j hj
    have hm_set : MeasurableSet {x | M x = 0 ∧ W.mulVec (e1v x) j = 0} :=
      (isClosed_eq hM_cont continuous_const).measurableSet.inter
        (isClosed_eq (he1v_cont j) continuous_const).measurableSet
    by_cases hw1 : W j 1 ≠ 0
    · refine volume_Ω_eq_zero_of_slice 2 hm_set (fun x hx => ?_)
      have hst_ne : (Real.sqrt (x 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hx.2.2.1).ne'
      have ha_ne : W j 1 * (Real.sqrt (x 1) : ℂ) ≠ 0 := mul_ne_zero hw1 hst_ne
      refine measure_mono_null (fun t ⟨htΩ, _, hjt⟩ => ?_)
        (volume_Ioo_cexp_neg_eq_zero (b := -(W j 0 * (Real.sqrt (1 - x 1) : ℂ) *
          Complex.exp (-Complex.I * (x 3 : ℂ)))) ha_ne)
      refine ⟨⟨htΩ.2.2.2.2.1, htΩ.2.2.2.2.2.1⟩, ?_⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), Function.update_self] at hjt
      linear_combination hjt
    · push_neg at hw1
      by_cases hw0 : W j 0 ≠ 0
      · have hempty : Ω ∩ {x | M x = 0 ∧ W.mulVec (e1v x) j = 0} = ∅ := by
          ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx _ hj0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1v, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, hw1, zero_mul, add_zero,
            mul_zero] at hj0
          have hst_ne : (Real.sqrt (1 - x 1) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hx.2.2.2.1])).ne'
          exact mul_ne_zero hw0 (mul_ne_zero hst_ne (Complex.exp_ne_zero _)) (by linear_combination -hj0)
        rw [hempty, measure_empty]
      · push_neg at hw0
        -- W j 0 = 0 and W j 1 = 0 => ‖W j 2‖ = 1 and W k 2 = 0 for all k ≠ j!
        have hrow_j := unitary3_row_eq hW j j
        simp only [↓reduceIte, hw0, hw1, zero_mul, zero_add] at hrow_j
        have hwj2 : W j 2 ≠ 0 := fun h => by rw [h, zero_mul] at hrow_j; exact zero_ne_one hrow_j
        have hw_other : ∀ k : Fin 3, k ≠ j → W k 2 = 0 := fun k hk => by
          have hr := unitary3_row_eq hW k j
          simp only [hk, ↓reduceIte, hw0, hw1, star_zero, mul_zero, zero_add] at hr
          exact (mul_eq_zero.mp hr).resolve_right (star_ne_zero.mpr hwj2)
        have hcol2_zero : ∀ k : Fin 3, k ≠ j → (W k 0 ≠ 0 ∨ W k 1 ≠ 0) := fun k hk => by
          by_contra h; push_neg at h
          have hr := unitary3_row_eq hW k k
          simp [h.1, h.2, hw_other k hk] at hr
        -- Helper: slice e0_k = 0 in φ₁ or φ₂
        have hslice_e0 : ∀ k : Fin 3, k ≠ j →
            volume (Ω ∩ {x | W.mulVec (e0 x) k = 0}) = 0 := fun k hk => by
          have he0_cont : Continuous (fun x => W.mulVec (e0 x) k) := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]; fun_prop
          rcases hcol2_zero k hk with hk0 | hk1
          · refine volume_Ω_eq_zero_of_slice 2 (isClosed_eq he0_cont continuous_const).measurableSet
              (fun x hx => ?_)
            have hct_ne : (Real.sqrt (x 1) : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr hx.2.2.1).ne'
            refine measure_mono_null (fun t ⟨htΩ, hkt⟩ => ?_)
              (volume_Ioo_cexp_eq_zero (b := W k 1 * (Real.sqrt (1 - x 1) : ℂ) *
                Complex.exp (Complex.I * (x 3 : ℂ))) (mul_ne_zero hk0 hct_ne))
            refine ⟨⟨htΩ.2.2.2.2.1, htΩ.2.2.2.2.2.1⟩, ?_⟩
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0,
              Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
              Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), Function.update_self,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, mul_zero, add_zero] at hkt
            rw [show W k 0 * (Real.sqrt (x 1) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
              W k 1 * (Real.sqrt (1 - x 1) : ℂ) * Complex.exp (Complex.I * (x 3 : ℂ)) =
              W k 0 * ((Real.sqrt (x 1) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) +
              W k 1 * ((Real.sqrt (1 - x 1) : ℂ) * Complex.exp (Complex.I * (x 3 : ℂ))) by ring]
            exact hkt
          · refine volume_Ω_eq_zero_of_slice 3 (isClosed_eq he0_cont continuous_const).measurableSet
              (fun x hx => ?_)
            have hst_ne : (Real.sqrt (1 - x 1) : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hx.2.2.2.1])).ne'
            refine measure_mono_null (fun t ⟨htΩ, hkt⟩ => ?_)
              (volume_Ioo_cexp_eq_zero (b := W k 0 * (Real.sqrt (x 1) : ℂ) *
                Complex.exp (Complex.I * (x 2 : ℂ))) (mul_ne_zero hk1 hst_ne))
            refine ⟨⟨htΩ.2.2.2.2.2.2.1, htΩ.2.2.2.2.2.2.2.1⟩, ?_⟩
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0,
              Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
              Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3), Function.update_self,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, mul_zero, add_zero] at hkt
            rw [show W k 1 * (Real.sqrt (1 - x 1) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
              W k 0 * (Real.sqrt (x 1) : ℂ) * Complex.exp (Complex.I * (x 2 : ℂ)) =
              W k 0 * ((Real.sqrt (x 1) : ℂ) * Complex.exp (Complex.I * (x 2 : ℂ))) +
              W k 1 * ((Real.sqrt (1 - x 1) : ℂ) * Complex.exp (Complex.I * (t : ℂ))) by ring]
            exact hkt
        have he0j : ∀ x : Fin 6 → ℝ, W.mulVec (e0 x) j = 0 := fun x => by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hw0, hw1]
        have he1j : ∀ x : Fin 6 → ℝ, W.mulVec (e1v x) j = 0 := fun x => by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1v, hw0, hw1]
        by_cases hij : i = j
        · by_cases h2j : (2 : Fin 3) = j
          · -- i = j = 2 => M x = W 2 2 ^ 2 * rl * e3 ≠ 0
            have hempty : Ω ∩ {x | M x = 0 ∧ W.mulVec (e1v x) j = 0} = ∅ := by
              ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
              intro hx hMx _
              have hval : M x = (Real.sqrt (x 0) : ℂ) * Complex.exp (Complex.I * (x 4 : ℂ)) * W 2 2 * W 2 2 := by
                have hMi : M x = (W * toMat (symVec x) * W.transpose) i 2 := rfl
                rw [hMi, hentry x hx.2.2.1.le hx.2.2.2.1.le]
                have he02 : W.mulVec (e0 x) 2 = 0 := by rw [h2j]; exact he0j x
                have he12 : W.mulVec (e1v x) 2 = 0 := by rw [h2j]; exact he1j x
                simp only [hij, ← h2j, he02, he12, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
              rw [hval] at hMx
              have hrl_ne : (Real.sqrt (x 0) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx.1).ne'
              have hw2 : W 2 2 ≠ 0 := by simpa [← h2j] using hwj2
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero hrl_ne (Complex.exp_ne_zero _)) hw2) hw2 hMx
            rw [hempty, measure_empty]
          · -- i = j ≠ 2 => M x = √(1-λ) * W j 2 * W.mulVec (e0 x) 2
            refine measure_mono_null (fun x ⟨hx, hMx, _⟩ => ?_) (hslice_e0 2 h2j)
            have hval : M x = (Real.sqrt (1 - x 0) : ℂ) * (W j 2 * W.mulVec (e0 x) 2) := by
              have hMi : M x = (W * toMat (symVec x) * W.transpose) i 2 := rfl
              rw [hMi, hentry x hx.2.2.1.le hx.2.2.2.1.le]
              simp only [hij, he0j, he1j, hw_other 2 h2j, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
            rw [hval] at hMx
            have hr_ne : (Real.sqrt (1 - x 0) : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hx.2.1])).ne'
            exact ⟨hx, (mul_eq_zero.mp ((mul_eq_zero.mp hMx).resolve_left hr_ne)).resolve_left hwj2⟩
        · have h2j : (2 : Fin 3) = j := (hj.resolve_left (Ne.symm hij)).symm
          -- 2 = j ≠ i => M x = √(1-λ) * W j 2 * W.mulVec (e0 x) i
          refine measure_mono_null (fun x ⟨hx, hMx, _⟩ => ?_) (hslice_e0 i hij)
          have hval : M x = (Real.sqrt (1 - x 0) : ℂ) * (W.mulVec (e0 x) i * W j 2) := by
            have hMi : M x = (W * toMat (symVec x) * W.transpose) i 2 := rfl
            rw [hMi, hentry x hx.2.2.1.le hx.2.2.2.1.le, h2j]
            have hwij : W i j = 0 := by rw [← h2j]; exact hw_other i hij
            simp only [he0j, he1j, hwij, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
          rw [hval] at hMx
          have hr_ne : (Real.sqrt (1 - x 0) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hx.2.1])).ne'
          exact ⟨hx, (mul_eq_zero.mp ((mul_eq_zero.mp hMx).resolve_left hr_ne)).resolve_right hwj2⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null (measure_union_null hS1_zero (hrow_zero i (Or.inl rfl)))
    (hrow_zero 2 (Or.inr rfl))

private lemma volume_Ω_LW_not_UStar_zero {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    volume {x ∈ Ω | ¬(LW_C W (symVec x) 3 ≠ 0 ∧ LW_C W (symVec x) 4 ≠ 0 ∧
      LW_C W (symVec x) 5 ≠ 0)} = 0 := by
  have hsub : {x ∈ Ω | ¬(LW_C W (symVec x) 3 ≠ 0 ∧ LW_C W (symVec x) 4 ≠ 0 ∧
      LW_C W (symVec x) 5 ≠ 0)} ⊆
      {x ∈ Ω | (W * toMat (symVec x) * W.transpose) 0 2 = 0} ∪
      {x ∈ Ω | (W * toMat (symVec x) * W.transpose) 1 2 = 0} ∪
      {x ∈ Ω | (W * toMat (symVec x) * W.transpose) 2 2 = 0} := by
    intro x ⟨hx, hn⟩
    simp only [not_and_or, not_not] at hn
    rcases hn with h | h | h
    · left; left; exact ⟨hx, h⟩
    · left; right; exact ⟨hx, h⟩
    · right; exact ⟨hx, h⟩
  exact measure_mono_null hsub (measure_union_null
    (measure_union_null (volume_Ω_LW_entry_zero hW 0) (volume_Ω_LW_entry_zero hW 1))
    (volume_Ω_LW_entry_zero hW 2))

-- ===== sec4g_main_510446.lean =====
/-! ### Section 4g: `nu` invariance, Takagi Tonelli, `lam`/`tr`/`T` laws, and `OMA.solution` -/

private lemma nu_map_eq_shifted (c : Fin 4 → Bool) {g : (Fin 6 → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Ω, g (symVec (shift4 c x)) = ∫⁻ x in Ω, g (symVec x) := by
  have hsym_m : Measurable symVec := by
    have hcont : Continuous symVec := by
      rw [continuous_pi_iff]; intro k; fin_cases k <;> simp only [symVec] <;> fun_prop
    exact hcont.measurable
  have hstep : ∀ (k : Fin 4) (f : (Fin 6 → ℝ) → ℝ≥0∞), Measurable f →
      (∀ x, f (Function.update x ⟨k.1 + 2, by omega⟩ (x ⟨k.1 + 2, by omega⟩ + 2 * Real.pi)) = f x) →
      ∫⁻ x in Ω, f (Function.update x ⟨k.1 + 2, by omega⟩
        (x ⟨k.1 + 2, by omega⟩ + if c k then Real.pi else 0)) =
      ∫⁻ x in Ω, f x := by
    intro k f hf hper
    cases hck : c k
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Function.update_eq_self]
    · simp only [↓reduceIte]
      exact volume_Ω_shift_one k hf hper
  let g0 := fun x => g (symVec x)
  have hg0 : Measurable g0 := hg.comp hsym_m
  have hper : ∀ (k : Fin 4) (x : Fin 6 → ℝ),
      g0 (Function.update x ⟨k.1 + 2, by omega⟩ (x ⟨k.1 + 2, by omega⟩ + 2 * Real.pi)) = g0 x :=
    fun k x => congrArg g (symVec_periodic x k)
  let s1 := fun (x : Fin 6 → ℝ) => Function.update x 2 (x 2 + if c 0 then Real.pi else 0)
  let s2 := fun (x : Fin 6 → ℝ) => Function.update x 3 (x 3 + if c 1 then Real.pi else 0)
  let s3 := fun (x : Fin 6 → ℝ) => Function.update x 4 (x 4 + if c 2 then Real.pi else 0)
  let s4 := fun (x : Fin 6 → ℝ) => Function.update x 5 (x 5 + if c 3 then Real.pi else 0)
  have hs_eq : ∀ x, shift4 c x = s4 (s3 (s2 (s1 x))) := by
    intro x; ext i; fin_cases i <;> simp [shift4, s1, s2, s3, s4, Function.update]
  simp_rw [hs_eq]
  -- Apply directly using symmetry of updating different coordinates
  have hswap : ∀ x, s4 (s3 (s2 (s1 x))) = s1 (s2 (s3 (s4 x))) := by
    intro x; ext i; fin_cases i <;> simp [s1, s2, s3, s4, Function.update]
  simp_rw [hswap]
  have hstep1 := hstep 0 (fun x => g0 x) hg0 (hper 0)
  have hstep2 := hstep 1 (fun x => g0 (s1 x)) (hg0.comp (by fun_prop)) (fun x => by
    have : s1 (Function.update x 3 (x 3 + 2 * Real.pi)) =
        Function.update (s1 x) 3 ((s1 x) 3 + 2 * Real.pi) := by
      ext i; fin_cases i <;> simp [s1, Function.update]
    exact (congrArg g0 this).trans (hper 1 _))
  have hstep3 := hstep 2 (fun x => g0 (s1 (s2 x))) (hg0.comp (by fun_prop)) (fun x => by
    have : s1 (s2 (Function.update x 4 (x 4 + 2 * Real.pi))) =
        Function.update (s1 (s2 x)) 4 ((s1 (s2 x)) 4 + 2 * Real.pi) := by
      ext i; fin_cases i <;> simp [s1, s2, Function.update]
    exact (congrArg g0 this).trans (hper 2 _))
  have hstep4 := hstep 3 (fun x => g0 (s1 (s2 (s3 x)))) (hg0.comp (by fun_prop)) (fun x => by
    have : s1 (s2 (s3 (Function.update x 5 (x 5 + 2 * Real.pi)))) =
        Function.update (s1 (s2 (s3 x))) 5 ((s1 (s2 (s3 x))) 5 + 2 * Real.pi) := by
      ext i; fin_cases i <;> simp [s1, s2, s3, Function.update]
    exact (congrArg g0 this).trans (hper 3 _))
  change ∫⁻ x in Ω, g0 (s1 (s2 (s3 (s4 x)))) = ∫⁻ x in Ω, g0 x
  exact hstep4.trans (hstep3.trans (hstep2.trans hstep1))

private lemma differentiableAt_arg_of_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    DifferentiableAt ℝ Complex.arg w := by
  have hlog : DifferentiableAt ℝ Complex.log w :=
    (Complex.hasDerivAt_log hw).differentiableAt.restrictScalars ℝ
  have harg : Complex.arg = fun z => (Complex.log z).im := by
    ext z; exact (Complex.log_im z).symm
  rw [harg]
  exact Complex.imCLM.differentiableAt.comp w hlog

private lemma isOpen_UGood_c (c : Fin 4 → Bool) : IsOpen (UGood_c c) := by
  have hcont_u : Continuous (unphase c) := by
    rw [continuous_pi_iff]; intro k; fin_cases k <;> simp only [unphase] <;> fun_prop
  have hbase : IsOpen {z : Fin 6 → ℂ |
      0 < ‖unphase c z 5‖ ^ 2 ∧ ‖unphase c z 5‖ ^ 2 < 1 ∧
      0 < ‖unphase c z 3‖ ^ 2 ∧ ‖unphase c z 3‖ ^ 2 < 1 - ‖unphase c z 5‖ ^ 2 ∧
      unphase c z 3 ∈ Complex.slitPlane ∧ unphase c z 4 ∈ Complex.slitPlane ∧
      unphase c z 5 ∈ Complex.slitPlane} := by
    have h1 := isOpen_lt (continuous_const (y := (0 : ℝ))) (((continuous_apply 5).comp hcont_u).norm.pow 2)
    have h2 := isOpen_lt (((continuous_apply 5).comp hcont_u).norm.pow 2) (continuous_const (y := (1 : ℝ)))
    have h3 := isOpen_lt (continuous_const (y := (0 : ℝ))) (((continuous_apply 3).comp hcont_u).norm.pow 2)
    have h4 := isOpen_lt (((continuous_apply 3).comp hcont_u).norm.pow 2)
      ((continuous_const (y := (1 : ℝ))).sub (((continuous_apply 5).comp hcont_u).norm.pow 2))
    have h5 := Complex.isOpen_slitPlane.preimage ((continuous_apply 3).comp hcont_u)
    have h6 := Complex.isOpen_slitPlane.preimage ((continuous_apply 4).comp hcont_u)
    have h7 := Complex.isOpen_slitPlane.preimage ((continuous_apply 5).comp hcont_u)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
  have hcont_zd : ContinuousOn (fun z => sgnB (c 3) * zDelta (unphase c z))
      {z : Fin 6 → ℂ |
        0 < ‖unphase c z 5‖ ^ 2 ∧ ‖unphase c z 5‖ ^ 2 < 1 ∧
        0 < ‖unphase c z 3‖ ^ 2 ∧ ‖unphase c z 3‖ ^ 2 < 1 - ‖unphase c z 5‖ ^ 2 ∧
        unphase c z 3 ∈ Complex.slitPlane ∧ unphase c z 4 ∈ Complex.slitPlane ∧
        unphase c z 5 ∈ Complex.slitPlane} := by
    intro z hz
    have harg3 : ContinuousAt (fun w : Fin 6 → ℂ => Complex.arg (unphase c w 3)) z :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Fin 6 → ℂ => unphase c w 3) (x := z)
        (differentiableAt_arg_of_slit hz.2.2.2.2.1).continuousAt
        (((continuous_apply 3).comp hcont_u).continuousAt)
    have harg4 : ContinuousAt (fun w : Fin 6 → ℂ => Complex.arg (unphase c w 4)) z :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Fin 6 → ℂ => unphase c w 4) (x := z)
        (differentiableAt_arg_of_slit hz.2.2.2.2.2.1).continuousAt
        (((continuous_apply 4).comp hcont_u).continuousAt)
    have harg5 : ContinuousAt (fun w : Fin 6 → ℂ => Complex.arg (unphase c w 5)) z :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Fin 6 → ℂ => unphase c w 5) (x := z)
        (differentiableAt_arg_of_slit hz.2.2.2.2.2.2).continuousAt
        (((continuous_apply 5).comp hcont_u).continuousAt)
    have ht_pos : 0 < ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) :=
      div_pos hz.2.2.1 (by linarith [hz.2.1])
    have ht_lt : ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) < 1 :=
      (div_lt_one (by linarith [hz.2.1])).mpr hz.2.2.2.1
    have hden_ne : ((Real.sqrt (‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) *
        (1 - ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2))) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (mul_pos ht_pos (by linarith))).ne'
    have hcont_t : ContinuousAt (fun w => ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2)) z :=
      ContinuousAt.div ((((continuous_apply 3).comp hcont_u).norm.pow 2).continuousAt)
        (continuousAt_const.sub (((continuous_apply 5).comp hcont_u).norm.pow 2).continuousAt) (by linarith [hz.2.1])
    have hcont_den : ContinuousAt (fun w => ((Real.sqrt (‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2) *
        (1 - ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2))) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuous_sqrt.continuousAt.comp (hcont_t.mul (continuousAt_const.sub hcont_t)))
    have hcont_exp : ContinuousAt (fun w => Complex.exp (Complex.I *
        ((Complex.arg (unphase c w 5) - Complex.arg (unphase c w 3) -
          Complex.arg (unphase c w 4) : ℝ) : ℂ))) z :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          ((harg5.sub harg3).sub harg4)))
    have hcont_rl : ContinuousAt (fun w => ((Real.sqrt (‖unphase c w 5‖ ^ 2) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuous_sqrt.continuousAt.comp (((continuous_apply 5).comp hcont_u).norm.pow 2).continuousAt)
    have hzd : ContinuousAt (fun w => sgnB (c 3) * zDelta (unphase c w)) z :=
      continuousAt_const.mul (ContinuousAt.neg
        ((ContinuousAt.mul (ContinuousAt.div ((continuous_apply 1).comp hcont_u).continuousAt hcont_den hden_ne)
          hcont_exp).add hcont_rl))
    exact hzd.continuousWithinAt
  have heq : UGood_c c = {z |
      0 < ‖unphase c z 5‖ ^ 2 ∧ ‖unphase c z 5‖ ^ 2 < 1 ∧
      0 < ‖unphase c z 3‖ ^ 2 ∧ ‖unphase c z 3‖ ^ 2 < 1 - ‖unphase c z 5‖ ^ 2 ∧
      unphase c z 3 ∈ Complex.slitPlane ∧ unphase c z 4 ∈ Complex.slitPlane ∧
      unphase c z 5 ∈ Complex.slitPlane} ∩
      (fun z => sgnB (c 3) * zDelta (unphase c z)) ⁻¹' Complex.slitPlane := by
    ext z; simp [UGood_c, and_assoc]
  rw [heq]
  exact hcont_zd.isOpen_inter_preimage hbase Complex.isOpen_slitPlane

private lemma differentiableAt_invU_c {c : Fin 4 → Bool} {z : Fin 6 → ℂ} (hz : z ∈ UGood_c c) :
    DifferentiableAt ℝ (invU_c c) z := by
  obtain ⟨h0l, h0r, h1l, h1r, h3s, h4s, h5s, hds⟩ := hz
  have hd_u : DifferentiableAt ℝ (unphase c) z := by
    rw [differentiableAt_pi]; intro k
    have hp : ∀ j : Fin 6, DifferentiableAt ℝ (fun w : Fin 6 → ℂ => w j) z :=
      fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt
    fin_cases k <;> simp only [unphase] <;> exact (hp _).const_mul _
  have hnorm_sq : ∀ j : Fin 6, DifferentiableAt ℝ (fun w : Fin 6 → ℂ => ‖unphase c w j‖ ^ 2) z := by
    intro j
    have heq : (fun w : Fin 6 → ℂ => ‖unphase c w j‖ ^ 2) =
        fun w => (unphase c w j).re ^ 2 + (unphase c w j).im ^ 2 := by
      ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    have hre := Complex.reCLM.differentiableAt.comp z ((ContinuousLinearMap.proj (R := ℝ) j).differentiableAt.comp z hd_u)
    have him := Complex.imCLM.differentiableAt.comp z ((ContinuousLinearMap.proj (R := ℝ) j).differentiableAt.comp z hd_u)
    exact (hre.pow 2).add (him.pow 2)
  have hd_lam := hnorm_sq 5
  have hd_proj : ∀ j : Fin 6, DifferentiableAt ℝ (fun w => unphase c w j) z := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt.comp z hd_u
  have hd_t : DifferentiableAt ℝ (fun w => ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2)) z := by
    have hden : DifferentiableAt ℝ (fun w => 1 - ‖unphase c w 5‖ ^ 2) z :=
      (differentiableAt_const (1 : ℝ)).sub hd_lam
    have hne : 1 - ‖unphase c z 5‖ ^ 2 ≠ 0 := by linarith [h0r]
    exact ((hnorm_sq 3).mul (hden.inv hne)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm)
  have hd_p1 : DifferentiableAt ℝ (fun w => Complex.arg (unphase c w 3)) z :=
    DifferentiableAt.comp (g := Complex.arg) (f := fun w => unphase c w 3) z
      (differentiableAt_arg_of_slit h3s) (hd_proj 3)
  have hd_p2 : DifferentiableAt ℝ (fun w => Complex.arg (unphase c w 4)) z :=
    DifferentiableAt.comp (g := Complex.arg) (f := fun w => unphase c w 4) z
      (differentiableAt_arg_of_slit h4s) (hd_proj 4)
  have hd_p3 : DifferentiableAt ℝ (fun w => Complex.arg (unphase c w 5)) z :=
    DifferentiableAt.comp (g := Complex.arg) (f := fun w => unphase c w 5) z
      (differentiableAt_arg_of_slit h5s) (hd_proj 5)
  have hd_sqrt_real : ∀ (f : (Fin 6 → ℂ) → ℝ), DifferentiableAt ℝ f z → f z ≠ 0 →
      DifferentiableAt ℝ (fun w => ((Real.sqrt (f w) : ℝ) : ℂ)) z := fun f hf hne =>
    Complex.ofRealCLM.differentiableAt.comp z ((Real.hasDerivAt_sqrt hne).differentiableAt.comp z hf)
  have ht_pos : 0 < ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) :=
    div_pos h1l (by linarith)
  have ht_lt : ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) < 1 :=
    (div_lt_one (by linarith)).mpr h1r
  have hd_den := hd_sqrt_real
    (fun w => ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2) *
      (1 - ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2)))
    (hd_t.mul ((differentiableAt_const (1 : ℝ)).sub hd_t))
    (mul_pos ht_pos (by linarith [ht_lt])).ne'
  have hden_ne : ((Real.sqrt (‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2) *
      (1 - ‖unphase c z 3‖ ^ 2 / (1 - ‖unphase c z 5‖ ^ 2))) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos ht_pos (by linarith))).ne'
  have hd_exp : DifferentiableAt ℝ (fun w => Complex.exp (Complex.I *
      ((Complex.arg (unphase c w 5) - Complex.arg (unphase c w 3) -
        Complex.arg (unphase c w 4) : ℝ) : ℂ))) z := by
    let farg : (Fin 6 → ℂ) → ℂ := fun w => Complex.I *
      ((Complex.arg (unphase c w 5) - Complex.arg (unphase c w 3) -
        Complex.arg (unphase c w 4) : ℝ) : ℂ)
    have hfarg : DifferentiableAt ℝ farg z :=
      (Complex.ofRealCLM.differentiableAt.comp z ((hd_p3.sub hd_p1).sub hd_p2)).const_mul Complex.I
    have hexp_d : DifferentiableAt ℝ Complex.exp (farg z) :=
      (Complex.hasDerivAt_exp (farg z)).differentiableAt.restrictScalars ℝ
    exact DifferentiableAt.comp (g := Complex.exp) (f := farg) z hexp_d hfarg
  have hd_rl := hd_sqrt_real _ hd_lam h0l.ne'
  have hd_zd : DifferentiableAt ℝ (fun w => sgnB (c 3) * zDelta (unphase c w)) z := by
    have hd1 : DifferentiableAt ℝ (fun w => unphase c w 1) z := hd_proj 1
    have hd_q : DifferentiableAt ℝ (fun w => unphase c w 1 /
        ((Real.sqrt (‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2) *
          (1 - ‖unphase c w 3‖ ^ 2 / (1 - ‖unphase c w 5‖ ^ 2))) : ℝ) : ℂ)) z :=
      (hd1.mul (hd_den.inv hden_ne)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm)
    have hd_z : DifferentiableAt ℝ (fun w => sgnB (c 3) * zDelta (unphase c w)) z :=
      ((hd_q.mul hd_exp).add hd_rl).neg.const_mul (sgnB (c 3))
    exact hd_z
  have hd_d : DifferentiableAt ℝ (fun w => Complex.arg (sgnB (c 3) * zDelta (unphase c w))) z :=
    DifferentiableAt.comp (g := Complex.arg) (f := fun w => sgnB (c 3) * zDelta (unphase c w)) z
      (differentiableAt_arg_of_slit hds) hd_zd
  rw [differentiableAt_pi]; intro i; fin_cases i
  · exact hd_lam
  · exact hd_t
  · exact hd_p1
  · exact hd_p2
  · exact hd_p3
  · exact hd_d

private lemma abs_det_fderiv_Phi {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (c c' : Fin 4 → Bool)
    {x : Fin 6 → ℝ} (hx : x ∈ Ω)
    (hz : LW_C W (symVec (shift4 c x)) ∈ UGood_c c') :
    let Φ := fun y => invU_c c' (LW_C W (symVec (shift4 c y)))
    HasFDerivAt Φ (fderiv ℝ Φ x) x ∧ |(fderiv ℝ Φ x).det| = 1 := by
  intro Φ
  have hshift_fd : ∀ (b : Fin 4 → Bool) (y : Fin 6 → ℝ),
      HasFDerivAt (shift4 b) (ContinuousLinearMap.id ℝ (Fin 6 → ℝ)) y := by
    intro b y
    rw [show ContinuousLinearMap.id ℝ (Fin 6 → ℝ) =
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i by
          ext v i; rfl,
      hasFDerivAt_pi]
    intro i
    have hpi : ∀ j : Fin 6, HasFDerivAt (fun w : Fin 6 → ℝ => w j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j) y :=
      fun j => hasFDerivAt_apply j y
    match i with
    | 0 => simpa [shift4] using hpi 0
    | 1 => simpa [shift4] using hpi 1
    | 2 => simpa only [shift4, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using (hpi 2).add_const (if b 0 then Real.pi else 0)
    | 3 => simpa only [shift4, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using (hpi 3).add_const (if b 1 then Real.pi else 0)
    | 4 => simpa only [shift4, Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using (hpi 4).add_const (if b 2 then Real.pi else 0)
    | 5 =>
      have h := (hpi 5).add_const (if b 3 then Real.pi else 0)
      exact h
  have hsym_c : ∀ (b : Fin 4 → Bool) (y : Fin 6 → ℝ), y ∈ Ω →
      HasFDerivAt (fun w => symVec (shift4 b w)) (J_sym (shift4 b y)) y := by
    intro b y hy
    have hfd : HasFDerivAt symVec (J_sym (shift4 b y)) (shift4 b y) :=
      hasFDerivAt_symVec_gen (x := shift4 b y) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1
    exact (hfd.comp y (hshift_fd b y)).congr_fderiv (by ext v j; simp)
  have hd_LW : DifferentiableAt ℝ (LW_C W) (symVec (shift4 c x)) :=
    (LW_C W).toContinuousLinearMap.differentiableAt
  have hd_inv : DifferentiableAt ℝ (invU_c c') (LW_C W (symVec (shift4 c x))) :=
    differentiableAt_invU_c hz
  have hd_Φ : DifferentiableAt ℝ Φ x := by
    change DifferentiableAt ℝ (invU_c c' ∘ (LW_C W ∘ fun w => symVec (shift4 c w))) x
    exact hd_inv.comp x (hd_LW.comp x (hsym_c c x hx).differentiableAt)
  refine ⟨hd_Φ.hasFDerivAt, ?_⟩
  -- Open neighborhood where symVec (shift4 c' (Φ y)) = LW_C W (symVec (shift4 c y))
  have hopen : IsOpen (Ω ∩ (fun y => LW_C W (symVec (shift4 c y))) ⁻¹' UGood_c c') :=
    isOpen_Ω.inter ((isOpen_UGood_c c').preimage ((LW_C W).toContinuousLinearMap.continuous.comp (by
      rw [continuous_pi_iff]; intro k; fin_cases k <;> simp only [symVec, shift4] <;> fun_prop)))
  have hx_mem : x ∈ Ω ∩ (fun y => LW_C W (symVec (shift4 c y))) ⁻¹' UGood_c c' := ⟨hx, hz⟩
  have hev : (fun y => symVec (shift4 c' (Φ y))) =ᶠ[𝓝 x]
      (fun y => LW_C W (symVec (shift4 c y))) := by
    filter_upwards [hopen.mem_nhds hx_mem] with y ⟨hyΩ, hyz⟩
    have hyU : toMat (LW_C W (symVec (shift4 c y))) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      have hU0 : toMat (symVec (shift4 c y)) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
        symVec_mem_unitary hyΩ.1.le hyΩ.2.1.le hyΩ.2.2.1.le hyΩ.2.2.2.1.le
      have hsym : (W * toMat (symVec (shift4 c y)) * W.transpose).IsSymm := by
        change (W * toMat (symVec (shift4 c y)) * W.transpose).transpose = _
        simp [Matrix.transpose_mul, (toMat_isSymm _).eq, Matrix.mul_assoc]
      change toMat (fromMat (W * toMat (symVec (shift4 c y)) * W.transpose)) ∈ _
      rw [toMat_fromMat hsym, Matrix.mem_unitaryGroup_iff]
      have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
      have hWW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
      have hWt : W.transpose * star W.transpose = 1 := by
        rw [show star W.transpose = (star W).transpose by ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.transpose_apply],
          ← Matrix.transpose_mul, hWW', Matrix.transpose_one]
      have hUU := Matrix.mem_unitaryGroup_iff.mp hU0
      calc W * toMat (symVec (shift4 c y)) * W.transpose *
            star (W * toMat (symVec (shift4 c y)) * W.transpose)
          = W * toMat (symVec (shift4 c y)) * (W.transpose * star W.transpose) *
            star (toMat (symVec (shift4 c y))) * star W := by simp [star_mul, Matrix.mul_assoc]
        _ = W * (toMat (symVec (shift4 c y)) * star (toMat (symVec (shift4 c y)))) * star W := by
            rw [hWt, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, hWW]
    obtain ⟨_, _, _, hsym⟩ := zDelta_unphase_eq c' hyz
    exact hsym hyU
  obtain ⟨x', hx'Ω, hx'eq, _⟩ := zDelta_unphase_eq c' hz
  have hΦx_b : 0 < shift4 c' (Φ x) 0 ∧ shift4 c' (Φ x) 0 < 1 ∧
      0 < shift4 c' (Φ x) 1 ∧ shift4 c' (Φ x) 1 < 1 := by
    change shift4 c' x' = shift4 c' (Φ x) at hx'eq
    rw [← hx'eq]
    exact ⟨hx'Ω.1, hx'Ω.2.1, hx'Ω.2.2.1, hx'Ω.2.2.2.1⟩
  have hfd_lhs : HasFDerivAt (fun y => symVec (shift4 c' (Φ y)))
      ((J_sym (shift4 c' (Φ x))).comp (fderiv ℝ Φ x)) x := by
    have hcomp := (hasFDerivAt_symVec_gen hΦx_b.1 hΦx_b.2.1 hΦx_b.2.2.1 hΦx_b.2.2.2).comp x
      ((hshift_fd c' (Φ x)).comp x hd_Φ.hasFDerivAt)
    exact hcomp.congr_fderiv (by ext v j; simp)
  have hfd_rhs : HasFDerivAt (fun y => LW_C W (symVec (shift4 c y)))
      ((LW_C W).toContinuousLinearMap.comp (J_sym (shift4 c x))) x :=
    (LW_C W).toContinuousLinearMap.hasFDerivAt.comp x (hsym_c c x hx)
  have hchain : (J_sym (shift4 c' (Φ x))).comp (fderiv ℝ Φ x) =
      (LW_C W).toContinuousLinearMap.comp (J_sym (shift4 c x)) :=
    (hfd_lhs.congr_of_eventuallyEq hev.symm).unique hfd_rhs
  -- Gram identity: Mᵀ * G(y') * M = G(x')
  let M : Matrix (Fin 6) (Fin 6) ℝ := LinearMap.toMatrix' (fderiv ℝ Φ x).toLinearMap
  have hG_eq : M.transpose * G_mat (shift4 c' (Φ x)) * M = G_mat (shift4 c x) := by
    have hbilin : ∀ v w : Fin 6 → ℝ,
        dotProduct v ((M.transpose * G_mat (shift4 c' (Φ x)) * M).mulVec w) =
          dotProduct v ((G_mat (shift4 c x)).mulVec w) := by
      intro v w
      have hl := congrArg (fun f : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℂ) => f v) hchain
      have hr := congrArg (fun f : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℂ) => f w) hchain
      have hip := congrArg₂ ip6 hl hr
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        ip6_LW_C hW] at hip
      have hx' : ip6 (J_sym (shift4 c x) v) (J_sym (shift4 c x) w) =
          dotProduct v ((G_mat (shift4 c x)).mulVec w) := by
        have hx0 : 0 < shift4 c x 0 := hx.1
        have hx0' : shift4 c x 0 < 1 := hx.2.1
        have hx1 : 0 < shift4 c x 1 := hx.2.2.1
        have hx1' : shift4 c x 1 < 1 := hx.2.2.2.1
        rw [← ip6_Q_inv (x := shift4 c x) hx1.le hx1'.le,
          Q_inv_J_sym_eq_gen hx0 hx0' hx1 hx1',
          Q_inv_J_sym_eq_gen hx0 hx0' hx1 hx1',
          ip6_B_map hx0 hx0']
        simp [G_mat, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec,
          Matrix.vecMul_transpose, Matrix.mul_assoc]
      have hy' : ip6 (J_sym (shift4 c' (Φ x)) (fderiv ℝ Φ x v))
          (J_sym (shift4 c' (Φ x)) (fderiv ℝ Φ x w)) =
          dotProduct v ((M.transpose * G_mat (shift4 c' (Φ x)) * M).mulVec w) := by
        rw [← ip6_Q_inv (x := shift4 c' (Φ x)) hΦx_b.2.2.1.le hΦx_b.2.2.2.le,
          Q_inv_J_sym_eq_gen hΦx_b.1 hΦx_b.2.1 hΦx_b.2.2.1 hΦx_b.2.2.2,
          Q_inv_J_sym_eq_gen hΦx_b.1 hΦx_b.2.1 hΦx_b.2.2.1 hΦx_b.2.2.2,
          ip6_B_map hΦx_b.1 hΦx_b.2.1]
        have hMv : M.mulVec v = fderiv ℝ Φ x v := by simp [M, LinearMap.toMatrix'_mulVec]
        have hMw : M.mulVec w = fderiv ℝ Φ x w := by simp [M, LinearMap.toMatrix'_mulVec]
        rw [← hMv, ← hMw]
        simp [G_mat, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec,
          Matrix.vecMul_transpose, Matrix.mul_assoc]
      linarith [hip, hx', hy']
    ext i j
    have := hbilin (Pi.single i 1) (Pi.single j 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hdet := congrArg Matrix.det hG_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_G_mat_gen (x := shift4 c' (Φ x)) hΦx_b.1 hΦx_b.2.1 hΦx_b.2.2.1 hΦx_b.2.2.2,
    det_G_mat_gen (x := shift4 c x) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1] at hdet
  have hsq : M.det ^ 2 = 1 := by linarith
  have habs : |M.det| = 1 := by nlinarith [abs_nonneg M.det, sq_abs M.det]
  rwa [show (fderiv ℝ Φ x).det = M.det by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']]

-- ===== sec4h_final_510446.lean =====
/-! ### Section 4h: Pushforward invariance, Takagi Tonelli, `lam`/`tr`/`T` laws, `OMA.solution` -/

private noncomputable def nuU : Measure (Fin 6 → ℂ) :=
  (ENNReal.ofReal ((2 * Real.pi) ^ 4))⁻¹ • ((volume.restrict Ω).map symVec)

private lemma symVec_cont : Continuous symVec := by
  rw [continuous_pi_iff]; intro k; fin_cases k <;> simp only [symVec] <;> fun_prop

private lemma volume_Ω_eq : volume Ω = ENNReal.ofReal ((2 * Real.pi) ^ 4) := by
  have heq : Ω = Set.univ.pi (fun i : Fin 6 =>
      match i with
      | 0 => Ioo 0 1 | 1 => Ioo 0 1
      | 2 => Ioo (-Real.pi) Real.pi | 3 => Ioo (-Real.pi) Real.pi
      | 4 => Ioo (-Real.pi) Real.pi | 5 => Ioo (-Real.pi) Real.pi) := by
    ext x; simp only [Ω, mem_setOf_eq, mem_univ_pi]
    constructor
    · rintro ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩ i
      fin_cases i <;> exact ⟨by assumption, by assumption⟩
    · intro h
      exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2,
        (h 3).1, (h 3).2, (h 4).1, (h 4).2, (h 5).1, (h 5).2⟩
  rw [heq, volume_pi_pi, Fin.prod_univ_six]
  simp only [Real.volume_Ioo]
  have hp : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [sub_zero, hp, ENNReal.ofReal_one, one_mul, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma isProb_nuU : IsProbabilityMeasure nuU := by
  constructor
  simp only [nuU, Measure.smul_apply, smul_eq_mul, Measure.map_apply symVec_cont.measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, volume_Ω_eq]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi) ^ 4)).ne'
    ENNReal.ofReal_ne_top

private lemma nuU_map_LW_eq_nuU {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    nuU.map (LW_C W) = nuU := by
  have hLW_m : Measurable (LW_C W) := (LW_C W).toContinuousLinearMap.measurable
  have hle : ∀ {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ)
      {g : (Fin 6 → ℂ) → ℝ≥0∞} (hg : Measurable g),
      ∫⁻ z, g (LW_C V z) ∂nuU ≤ ∫⁻ z, g z ∂nuU := by
    intro V hV g hg
    -- Measurable partition of UStar into 16 cells D c ⊆ UGood_c c
    let UStar : Set (Fin 6 → ℂ) := {z | z 3 ≠ 0 ∧ z 4 ≠ 0 ∧ z 5 ≠ 0}
    have hUStar_m : MeasurableSet UStar :=
      (isOpen_ne_fun (continuous_apply 3) continuous_const).measurableSet.inter
        ((isOpen_ne_fun (continuous_apply 4) continuous_const).measurableSet.inter
          (isOpen_ne_fun (continuous_apply 5) continuous_const).measurableSet)
    let e16 : Fin 16 ≃ (Fin 4 → Bool) := (Fintype.equivFinOfCardEq (by decide : Fintype.card (Fin 4 → Bool) = 16)).symm
    let D : Fin 16 → Set (Fin 6 → ℂ) := fun k =>
      UStar ∩ UGood_c (e16 k) ∩ ⋂ (j : Fin 16) (_ : j < k), (UGood_c (e16 j))ᶜ
    have hDm : ∀ k, MeasurableSet (D k) := fun k =>
      (hUStar_m.inter (isOpen_UGood_c _).measurableSet).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (isOpen_UGood_c _).measurableSet.compl)
    have hD_sub : ∀ k, D k ⊆ UGood_c (e16 k) := fun k z hz => hz.1.2
    have hD_disj : Pairwise (Function.onFun Disjoint D) := by
      intro k1 k2 hne
      rw [Function.onFun, Set.disjoint_iff]
      intro z ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (mem_iInter₂.mp h2.2 k1 hlt) h1.1.2
      · exact (mem_iInter₂.mp h1.2 k2 hgt) h2.1.2
    have hD_union : ∀ z ∈ UStar, toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ → ∃ k, z ∈ D k := by
      intro z hzS hzU
      obtain ⟨c, hc⟩ := exists_UGood_c_of_UStar hzU hzS.1 hzS.2.1 hzS.2.2
      let P : ℕ → Prop := fun n => ∃ h : n < 16, z ∈ UGood_c (e16 ⟨n, h⟩)
      have hP : ∃ n, P n := ⟨(e16.symm c).1, (e16.symm c).2, by simpa using hc⟩
      classical
      let m := Nat.find hP
      have hm := Nat.find_spec hP
      refine ⟨⟨m, hm.1⟩, ⟨hzS, hm.2⟩, mem_iInter₂.mpr fun j hj hmem => ?_⟩
      exact Nat.find_min hP hj ⟨j.2, hmem⟩
    have hshift_U : ∀ c : Fin 4 → Bool, ∀ x ∈ Ω,
        toMat (symVec (shift4 c x)) ∈ Matrix.unitaryGroup (Fin 3) ℂ := fun c x hx =>
      symVec_mem_unitary hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.1.le
    have hLW_U : ∀ z, toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ →
        toMat (LW_C V z) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      intro z hzU
      have hsym : (V * toMat z * V.transpose).IsSymm := by
        change (V * toMat z * V.transpose).transpose = _
        simp [Matrix.transpose_mul, (toMat_isSymm z).eq, Matrix.mul_assoc]
      change toMat (fromMat (V * toMat z * V.transpose)) ∈ _
      rw [toMat_fromMat hsym, Matrix.mem_unitaryGroup_iff]
      have hVV := Matrix.mem_unitaryGroup_iff.mp hV
      have hVV' := Matrix.mem_unitaryGroup_iff'.mp hV
      have hVt : V.transpose * star V.transpose = 1 := by
        rw [show star V.transpose = (star V).transpose by ext a b; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.transpose_apply],
          ← Matrix.transpose_mul, hVV', Matrix.transpose_one]
      have hzz := Matrix.mem_unitaryGroup_iff.mp hzU
      calc V * toMat z * V.transpose * star (V * toMat z * V.transpose)
          = V * toMat z * (V.transpose * star V.transpose) * star (toMat z) * star V := by
              simp [star_mul, Matrix.mul_assoc]
        _ = V * (toMat z * star (toMat z)) * star V := by rw [hVt, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hzz, Matrix.mul_one, hVV]
    have hnu_split : ∀ (h : (Fin 6 → ℂ) → ℝ≥0∞), Measurable h →
        ∫⁻ z, h z ∂nuU = (ENNReal.ofReal ((2 * Real.pi) ^ 4))⁻¹ *
          ∑ k : Fin 16, ∫⁻ x in {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k},
            h (symVec (shift4 (e16 k) x)) := by
      intro h hh
      simp only [nuU, lintegral_smul_measure, smul_eq_mul, lintegral_map hh symVec_cont.measurable]
      congr 1
      have hnull0 : volume {x ∈ Ω | symVec x ∉ UStar} = 0 := by
        have : {x ∈ Ω | symVec x ∉ UStar} = ∅ := by
          ext x; simp only [mem_setOf_eq, UStar, mem_empty_iff_false, iff_false, not_and, not_not]
          intro hx
          have h0 := (symVec_mem_UGood hx)
          have h5 : symVec x 5 ≠ 0 := fun h => by have := h0.1; rw [h, norm_zero] at this; norm_num at this
          have h3 : symVec x 3 ≠ 0 := fun h => by have := h0.2.2.1; rw [h, norm_zero] at this; norm_num at this
          have h4 : symVec x 4 ≠ 0 := fun h => by
            have hnv : ‖symVec x 4‖ ^ 2 = (1 - x 0) * (1 - x 1) := by
              simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (by linarith [hx.2.1] : 0 ≤ 1 - x 0),
                Real.sq_sqrt (by linarith [hx.2.2.2.1] : 0 ≤ 1 - x 1)]
            rw [h, norm_zero] at hnv; norm_num at hnv
            have hp1 : 0 < 1 - x 0 := sub_pos.mpr hx.2.1
            have hp2 : 0 < 1 - x 1 := sub_pos.mpr hx.2.2.2.1
            rcases hnv with h0' | h1' <;> linarith
          tauto
        rw [this, measure_empty]
      have hpart : ∫⁻ x in Ω, h (symVec x) =
          ∑ k : Fin 16, ∫⁻ x in {x ∈ Ω | symVec x ∈ D k}, h (symVec x) := by
        rw [← lintegral_biUnion_finset (s := Finset.univ)
          (t := fun k : Fin 16 => {x ∈ Ω | symVec x ∈ D k})
          (fun a _ b _ hab => by
            rw [Function.onFun, Set.disjoint_iff]
            intro x ⟨h1, h2⟩; exact Set.disjoint_iff.mp (hD_disj hab) ⟨h1.2, h2.2⟩)
          (fun k _ => isOpen_Ω.measurableSet.inter (symVec_cont.measurable (hDm k)))]
        refine setLIntegral_congr ?_
        have hsub' : (⋃ k ∈ (Finset.univ : Finset (Fin 16)), {x ∈ Ω | symVec x ∈ D k}) ⊆ Ω := by
          intro x hx; simp only [mem_iUnion, Finset.mem_univ, exists_const, mem_setOf_eq] at hx
          obtain ⟨k, hxΩ, _⟩ := hx; exact hxΩ
        refine ae_eq_set.mpr ⟨?_, by rw [diff_eq_empty.mpr hsub', measure_empty]⟩
        refine measure_mono_null (fun x ⟨hxΩ, hxnot⟩ => ?_) hnull0
        refine ⟨hxΩ, fun hxS => hxnot ?_⟩
        obtain ⟨k, hk⟩ := hD_union (symVec x) hxS (symVec_mem_unitary hxΩ.1.le hxΩ.2.1.le hxΩ.2.2.1.le hxΩ.2.2.2.1.le)
        exact mem_biUnion (Finset.mem_univ k) ⟨hxΩ, hk⟩
      rw [hpart]; congr 1; ext k
      have hstep_sh := nu_map_eq_shifted (e16 k) (hh.indicator (hDm k))
      have hsh_m : Measurable (shift4 (e16 k)) := by
        refine (Continuous.measurable ?_)
        rw [continuous_pi_iff]; intro i
        match i with
        | 0 => exact continuous_apply 0
        | 1 => exact continuous_apply 1
        | 2 => exact (continuous_apply 2).add continuous_const
        | 3 => exact (continuous_apply 3).add continuous_const
        | 4 => exact (continuous_apply 4).add continuous_const
        | 5 => exact (continuous_apply 5).add continuous_const
      have hl : ∫⁻ x in {x ∈ Ω | symVec x ∈ D k}, h (symVec x) =
          ∫⁻ x in Ω, (D k).indicator h (symVec x) := by
        rw [show {x ∈ Ω | symVec x ∈ D k} = Ω ∩ symVec ⁻¹' D k from rfl,
          ← lintegral_indicator (isOpen_Ω.measurableSet.inter (symVec_cont.measurable (hDm k))),
          ← lintegral_indicator isOpen_Ω.measurableSet]
        congr 1; ext x
        by_cases hx : x ∈ Ω <;> by_cases hd : symVec x ∈ D k <;> simp [Set.indicator, hx, hd]
      have hr : ∫⁻ x in Ω, (D k).indicator h (symVec (shift4 (e16 k) x)) =
          ∫⁻ x in {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k}, h (symVec (shift4 (e16 k) x)) := by
        rw [show {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k} = Ω ∩ (symVec ∘ shift4 (e16 k)) ⁻¹' D k from rfl,
          ← lintegral_indicator (isOpen_Ω.measurableSet.inter
            ((symVec_cont.measurable.comp hsh_m) (hDm k))),
          ← lintegral_indicator isOpen_Ω.measurableSet]
        congr 1; ext x
        by_cases hx : x ∈ Ω <;> by_cases hd : symVec (shift4 (e16 k) x) ∈ D k <;> simp [Set.indicator, hx, hd]
      exact hl.trans (hstep_sh.symm.trans hr)
    have hV_m : Measurable (LW_C V) := (LW_C V).toContinuousLinearMap.measurable
    change ∫⁻ z, (g ∘ LW_C V) z ∂nuU ≤ ∫⁻ z, g z ∂nuU
    rw [hnu_split (g ∘ LW_C V) (hg.comp hV_m), hnu_split g hg]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    -- Decompose each k term over k' : Fin 16 and change variables by Φ_{k, k'}
    let s : Fin 16 → Fin 16 → Set (Fin 6 → ℝ) := fun k k' =>
      {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k ∧ LW_C V (symVec (shift4 (e16 k) x)) ∈ D k'}
    let Φ : Fin 16 → Fin 16 → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun k k' y =>
      invU_c (e16 k') (LW_C V (symVec (shift4 (e16 k) y)))
    have hsm : ∀ k k', MeasurableSet (s k k') := fun k k' => by
      have hc : Continuous (fun y => symVec (shift4 (e16 k) y)) :=
        symVec_cont.comp (by rw [continuous_pi_iff]; intro i; fin_cases i <;> simp only [shift4] <;> fun_prop)
      exact isOpen_Ω.measurableSet.inter
        ((hc.measurable (hDm k)).inter (((LW_C V).toContinuousLinearMap.continuous.comp hc).measurable (hDm k')))
    have hLHS : ∑ k : Fin 16, ∫⁻ x in {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k},
          g (LW_C V (symVec (shift4 (e16 k) x))) =
        ∑ k : Fin 16, ∑ k' : Fin 16, ∫⁻ x in s k k', g (LW_C V (symVec (shift4 (e16 k) x))) := by
      congr 1; ext k
      rw [← lintegral_biUnion_finset (s := Finset.univ) (t := fun k' : Fin 16 => s k k')
        (fun a _ b _ hab => Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ =>
          Set.disjoint_iff.mp (hD_disj hab) ⟨h1.2.2, h2.2.2⟩)
        (fun k' _ => hsm k k')]
      refine setLIntegral_congr ?_
      have hsub' : (⋃ k' ∈ (Finset.univ : Finset (Fin 16)), s k k') ⊆
          {x ∈ Ω | symVec (shift4 (e16 k) x) ∈ D k} := by
        intro x hx; simp only [mem_iUnion, Finset.mem_univ, exists_const, s, mem_setOf_eq] at hx
        obtain ⟨k', hxΩ, hxk, _⟩ := hx; exact ⟨hxΩ, hxk⟩
      refine ae_eq_set.mpr ⟨?_, by rw [diff_eq_empty.mpr hsub', measure_empty]⟩
      have hnull_k : volume {x ∈ Ω | ¬(LW_C V (symVec (shift4 (e16 k) x)) 3 ≠ 0 ∧
          LW_C V (symVec (shift4 (e16 k) x)) 4 ≠ 0 ∧
          LW_C V (symVec (shift4 (e16 k) x)) 5 ≠ 0)} = 0 := by
        have hzero := volume_Ω_LW_not_UStar_zero hV
        let Sbad : Set (Fin 6 → ℂ) := {z | ¬(LW_C V z 3 ≠ 0 ∧ LW_C V z 4 ≠ 0 ∧ LW_C V z 5 ≠ 0)}
        have hSbad_m : MeasurableSet Sbad :=
          ((isOpen_ne_fun ((continuous_apply 3).comp (LW_C V).toContinuousLinearMap.continuous) continuous_const).measurableSet.inter
            ((isOpen_ne_fun ((continuous_apply 4).comp (LW_C V).toContinuousLinearMap.continuous) continuous_const).measurableSet.inter
              (isOpen_ne_fun ((continuous_apply 5).comp (LW_C V).toContinuousLinearMap.continuous) continuous_const).measurableSet)).compl
        have heq1 := nu_map_eq_shifted (e16 k) (Measurable.indicator (f := fun _ : Fin 6 → ℂ => (1 : ℝ≥0∞)) measurable_const hSbad_m)
        have h0 : ∫⁻ x in Ω, Sbad.indicator (fun _ => (1 : ℝ≥0∞)) (symVec x) = 0 := by
          rw [show (fun x => Sbad.indicator (fun _ => (1 : ℝ≥0∞)) (symVec x)) =
              (symVec ⁻¹' Sbad).indicator (fun _ => (1 : ℝ≥0∞)) by ext x; simp [Set.indicator],
            lintegral_indicator (symVec_cont.measurable hSbad_m), lintegral_const, one_mul,
            Measure.restrict_restrict (symVec_cont.measurable hSbad_m), Measure.restrict_apply_univ, inter_comm]
          convert hzero using 2; ext x; simp [Sbad, Set.mem_inter_iff]
        have hc : Continuous (fun y => symVec (shift4 (e16 k) y)) :=
          symVec_cont.comp (by rw [continuous_pi_iff]; intro i; fin_cases i <;> simp only [shift4] <;> fun_prop)
        rw [h0, show (fun x => Sbad.indicator (fun _ => (1 : ℝ≥0∞)) (symVec (shift4 (e16 k) x))) =
            ((fun y => symVec (shift4 (e16 k) y)) ⁻¹' Sbad).indicator (fun _ => (1 : ℝ≥0∞)) by ext x; simp [Set.indicator],
          lintegral_indicator (hc.measurable hSbad_m), lintegral_const, one_mul,
          Measure.restrict_restrict (hc.measurable hSbad_m), Measure.restrict_apply_univ, inter_comm] at heq1
        convert heq1 using 2; ext x; simp [Sbad, Set.mem_inter_iff]
      refine measure_mono_null (fun x ⟨⟨hxΩ, hxk⟩, hxnot⟩ => ?_) hnull_k
      refine ⟨hxΩ, fun hstar => hxnot ?_⟩
      obtain ⟨k', hk'⟩ := hD_union _ hstar (hLW_U _ (hshift_U (e16 k) x hxΩ))
      exact mem_biUnion (Finset.mem_univ k') ⟨hxΩ, hxk, hk'⟩
    simp only [Function.comp_apply]
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_le_sum fun k' _ => ?_
    have hinj_kk' : ∀ k : Fin 16, InjOn (Φ k k') (s k k') := by
      intro k x hx y hy hxy
      obtain ⟨_, _, _, h1_imp⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hx.2.2)
      obtain ⟨_, _, _, h2_imp⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hy.2.2)
      have h1 := h1_imp (hLW_U _ (hshift_U _ x hx.1))
      have h2 := h2_imp (hLW_U _ (hshift_U _ y hy.1))
      have hLW_eq : LW_C V (symVec (shift4 (e16 k) x)) = LW_C V (symVec (shift4 (e16 k) y)) := by
        dsimp only [Φ] at hxy
        rw [← h1, ← h2, hxy]
      have hsym_eq : symVec (shift4 (e16 k) x) = symVec (shift4 (e16 k) y) := by
        have : ip6 (LW_C V (symVec (shift4 (e16 k) x) - symVec (shift4 (e16 k) y)))
            (LW_C V (symVec (shift4 (e16 k) x) - symVec (shift4 (e16 k) y))) = 0 := by
          rw [map_sub, hLW_eq, sub_self]; simp [ip6]
        rw [ip6_LW_C hV, ← dot_eIso] at this
        have h0 : eIso (symVec (shift4 (e16 k) x) - symVec (shift4 (e16 k) y)) = 0 := by
          ext i
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp this i (Finset.mem_univ i))
        exact sub_eq_zero.mp (eIso.injective (by simpa using h0))
      have hinv_eq := congrArg (invU_c (e16 k)) hsym_eq
      have hleft : ∀ w ∈ Ω, invU_c (e16 k) (symVec (shift4 (e16 k) w)) = w := by
        intro w hw
        have hu := unphase_symVec_shift4 (e16 k) w
        simp only [invU_c, hu]
        obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩ := hw
        have hnu : ‖symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 3‖ ^ 2 = (1 - w 0) * w 1 := by
          simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (by linarith : 0 ≤ 1 - w 0), Real.sq_sqrt h1l.le]
        have hnw : ‖symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 5‖ ^ 2 = w 0 := by
          simp [symVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0l.le]
        have hu_a := (norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - w 0)) (Real.sqrt_pos.mpr h1l)) h2l h2r).2
        have hv_a := (norm_mul_cexp_slit (mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 - w 0)) (Real.sqrt_pos.mpr (by linarith : 0 < 1 - w 1))) h3l h3r).2
        have hw_a := (norm_mul_cexp_slit (Real.sqrt_pos.mpr h0l) h4l h4r).2
        have hd_a := (norm_mul_cexp_slit zero_lt_one h5l h5r).2
        have hzd : sgnB (e16 k 3) * zDelta (symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0]) =
            Complex.exp (Complex.I * (w 5 : ℂ)) := by
          have ht : ‖symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 3‖ ^ 2 /
              (1 - ‖symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 5‖ ^ 2) = w 1 := by
            rw [hnu, hnw]; field_simp [show 1 - w 0 ≠ 0 by linarith]
          have hp1 : Complex.arg (symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 3) = w 2 := by
            simpa [symVec, Complex.ofReal_mul] using hu_a
          have hp2 : Complex.arg (symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 4) = w 3 := by
            simpa [symVec, Complex.ofReal_mul] using hv_a
          have hp3 : Complex.arg (symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 5) = w 4 := by
            simpa [symVec] using hw_a
          have hval1 : symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 1 =
              Complex.exp (Complex.I * (w 2 : ℂ)) * Complex.exp (Complex.I * (w 3 : ℂ)) *
              Complex.exp (-Complex.I * (w 4 : ℂ)) *
              (-(sgnB (e16 k 3) * Complex.exp (Complex.I * (w 5 : ℂ)) + (Real.sqrt (w 0) : ℂ)) *
                (Real.sqrt (w 1) : ℂ) * (Real.sqrt (1 - w 1) : ℂ)) := by
            simp only [symVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
              Matrix.cons_val, Matrix.head_cons, cexp_add_bool_pi]
          have hcexp_cancel :
              Complex.exp (Complex.I * (w 2 : ℂ)) * Complex.exp (Complex.I * (w 3 : ℂ)) *
              Complex.exp (-Complex.I * (w 4 : ℂ)) *
              Complex.exp (Complex.I * ((w 4 - w 2 - w 3 : ℝ) : ℂ)) = 1 := by
            simp only [← Complex.exp_add]
            have : Complex.I * (w 2 : ℂ) + Complex.I * (w 3 : ℂ) + -Complex.I * (w 4 : ℂ) +
                Complex.I * ((w 4 - w 2 - w 3 : ℝ) : ℂ) = 0 := by push_cast; ring
            rw [this, Complex.exp_zero]
          have hne1 : (Real.sqrt (w 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1l).ne'
          have hne2 : (Real.sqrt (1 - w 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - w 1)).ne'
          rw [zDelta]
          have ht' : ‖symVec ![w 0, w 1, w 2, w 3, w 4, w 5 + if e16 k 3 then Real.pi else 0] 3‖ ^ 2 / (1 - w 0) = w 1 := by
            have htmp := ht; rw [hnw] at htmp; exact htmp
          rw [hnw, ht', hp1, hp2, hp3, hval1, Real.sqrt_mul h1l.le, Complex.ofReal_mul]
          field_simp [hne1, hne2]
          rw [show -(Complex.I * (w 4 : ℂ)) = -Complex.I * (w 4 : ℂ) by ring]
          linear_combination sgnB (e16 k 3) * (sgnB (e16 k 3) * Complex.exp (Complex.I * (w 5 : ℂ)) + (Real.sqrt (w 0) : ℂ)) * hcexp_cancel +
            Complex.exp (Complex.I * (w 5 : ℂ)) * sgnB_mul_self (e16 k 3)
        ext i; fin_cases i
        · simp [hnw]
        · simp [hnu, hnw]; field_simp [show 1 - w 0 ≠ 0 by linarith]
        · simpa [symVec, Complex.ofReal_mul] using hu_a
        · simpa [symVec, Complex.ofReal_mul] using hv_a
        · simpa [symVec] using hw_a
        · simpa [hzd] using hd_a
      rwa [hleft x hx.1, hleft y hy.1] at hinv_eq
    have hstep_img : ∀ k : Fin 16,
        ∫⁻ x in s k k', g (LW_C V (symVec (shift4 (e16 k) x))) =
          ∫⁻ y in Φ k k' '' s k k', g (symVec (shift4 (e16 k') y)) := by
      intro k
      have hfd : ∀ x ∈ s k k', HasFDerivWithinAt (Φ k k') (fderiv ℝ (Φ k k') x) (s k k') x :=
        fun x hx => (abs_det_fderiv_Phi hV (e16 k) (e16 k') hx.1 (hD_sub k' hx.2.2)).1.hasFDerivWithinAt
      have hdet : ∀ x ∈ s k k', ENNReal.ofReal |(fderiv ℝ (Φ k k') x).det| = 1 :=
        fun x hx => by rw [(abs_det_fderiv_Phi hV (e16 k) (e16 k') hx.1 (hD_sub k' hx.2.2)).2, ENNReal.ofReal_one]
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hsm k k') hfd (hinj_kk' k) (fun y => g (symVec (shift4 (e16 k') y)))]
      refine setLIntegral_congr_fun (hsm k k') (fun x hx => ?_)
      obtain ⟨_, _, _, hback_imp⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hx.2.2)
      rw [hdet x hx, one_mul, hback_imp (hLW_U _ (hshift_U _ x hx.1))]
    simp_rw [hstep_img]
    have hdisj_img : Pairwise (Function.onFun Disjoint fun k : Fin 16 => Φ k k' '' s k k') := by
      intro k1 k2 hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro y ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, heq⟩⟩
      obtain ⟨_, _, _, h1_imp⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hx1.2.2)
      obtain ⟨_, _, _, h2_imp⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hx2.2.2)
      have h1 := h1_imp (hLW_U _ (hshift_U _ x1 hx1.1))
      have h2 := h2_imp (hLW_U _ (hshift_U _ x2 hx2.1))
      have hLW_eq : LW_C V (symVec (shift4 (e16 k1) x1)) = LW_C V (symVec (shift4 (e16 k2) x2)) := by
        dsimp only [Φ] at heq
        rw [← h1, ← h2, heq]
      have hsym_eq : symVec (shift4 (e16 k1) x1) = symVec (shift4 (e16 k2) x2) := by
        have : ip6 (LW_C V (symVec (shift4 (e16 k1) x1) - symVec (shift4 (e16 k2) x2)))
            (LW_C V (symVec (shift4 (e16 k1) x1) - symVec (shift4 (e16 k2) x2))) = 0 := by
          rw [map_sub, hLW_eq, sub_self]; simp [ip6]
        rw [ip6_LW_C hV, ← dot_eIso] at this
        have h0 : eIso (symVec (shift4 (e16 k1) x1) - symVec (shift4 (e16 k2) x2)) = 0 := by
          ext i
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp this i (Finset.mem_univ i))
        exact sub_eq_zero.mp (eIso.injective (by simpa using h0))
      exact Set.disjoint_iff.mp (hD_disj hne) ⟨hx1.2.1, hsym_eq ▸ hx2.2.1⟩
    have hm_img : ∀ k : Fin 16, MeasurableSet (Φ k k' '' s k k') := fun k =>
      MeasureTheory.measurable_image_of_fderivWithin (hsm k k')
        (fun x hx => (abs_det_fderiv_Phi hV (e16 k) (e16 k') hx.1 (hD_sub k' hx.2.2)).1.hasFDerivWithinAt)
        (hinj_kk' k)
    rw [← lintegral_biUnion_finset (s := Finset.univ) (t := fun k => Φ k k' '' s k k') (fun a _ b _ hab => hdisj_img hab) (fun k _ => hm_img k)]
    apply lintegral_mono_set
    intro y hy
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hy
    rcases hy with ⟨k, x, hx, rfl⟩
    obtain ⟨x', hx'Ω, hx'sh, hx'eq⟩ := zDelta_unphase_eq (e16 k') (hD_sub k' hx.2.2)
    have hx'_eq : x' = Φ k k' x := by
      have hsh : ∀ i : Fin 6, shift4 (e16 k') x' i = shift4 (e16 k') (Φ k k' x) i :=
        fun i => congrFun hx'sh i
      ext i
      match i with
      | 0 => exact hsh 0
      | 1 => exact hsh 1
      | 2 =>
        have h : x' 2 + (if e16 k' 0 then Real.pi else 0) = Φ k k' x 2 + (if e16 k' 0 then Real.pi else 0) := hsh 2
        linarith
      | 3 =>
        have h : x' 3 + (if e16 k' 1 then Real.pi else 0) = Φ k k' x 3 + (if e16 k' 1 then Real.pi else 0) := hsh 3
        linarith
      | 4 =>
        have h : x' 4 + (if e16 k' 2 then Real.pi else 0) = Φ k k' x 4 + (if e16 k' 2 then Real.pi else 0) := hsh 4
        linarith
      | 5 =>
        have h : x' 5 + (if e16 k' 3 then Real.pi else 0) = Φ k k' x 5 + (if e16 k' 3 then Real.pi else 0) := hsh 5
        linarith
    refine ⟨hx'_eq ▸ hx'Ω, ?_⟩
    have hback := hx'eq (hLW_U _ (hshift_U _ x hx.1))
    dsimp only [Φ]
    rw [hback]
    exact hx.2.2
  ext S hS
  rw [Measure.map_apply hLW_m hS]
  have h1 := hle hW (Measurable.indicator (f := fun _ : Fin 6 → ℂ => (1 : ℝ≥0∞)) measurable_const hS)
  have hWinv : star W ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hW
  have hcomp : ∀ z, LW_C (star W) (LW_C W z) = z := by
    intro z
    have hsym : (W * toMat z * W.transpose).IsSymm := by
      change (W * toMat z * W.transpose).transpose = _
      simp [Matrix.transpose_mul, (toMat_isSymm z).eq, Matrix.mul_assoc]
    simp only [LW_C, LinearMap.coe_mk, AddHom.coe_mk, toMat_fromMat hsym]
    have hWW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
    have hWt : W.transpose * (star W).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hW, Matrix.transpose_one]
    calc fromMat (star W * (W * toMat z * W.transpose) * (star W).transpose)
        = fromMat ((star W * W) * toMat z * (W.transpose * (star W).transpose)) := by
            simp [Matrix.mul_assoc]
      _ = fromMat (toMat z) := by rw [hWW', hWt, Matrix.one_mul, Matrix.mul_one]
      _ = z := fromMat_toMat z
  have hcomp' : ∀ z, LW_C W (LW_C (star W) z) = z := by
    intro z
    have hsym : (star W * toMat z * (star W).transpose).IsSymm := by
      change (star W * toMat z * (star W).transpose).transpose = _
      simp [Matrix.transpose_mul, (toMat_isSymm z).eq, Matrix.mul_assoc]
    simp only [LW_C, LinearMap.coe_mk, AddHom.coe_mk, toMat_fromMat hsym]
    have hWW' : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
    have hWt : (star W).transpose * W.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hW, Matrix.transpose_one]
    calc fromMat (W * (star W * toMat z * (star W).transpose) * W.transpose)
        = fromMat ((W * star W) * toMat z * ((star W).transpose * W.transpose)) := by
            simp [Matrix.mul_assoc]
      _ = fromMat (toMat z) := by rw [hWW', hWt, Matrix.one_mul, Matrix.mul_one]
      _ = z := fromMat_toMat z
  have h2 := hle hWinv ((Measurable.indicator (f := fun _ : Fin 6 → ℂ => (1 : ℝ≥0∞)) measurable_const hS).comp hLW_m)
  simp only [Function.comp_apply, hcomp'] at h2
  have h1' : ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C W z) ∂nuU = nuU (LW_C W ⁻¹' S) := by
    rw [show (fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C W z)) = (LW_C W ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) by
        ext z; rfl,
      lintegral_indicator (hLW_m hS), lintegral_const, one_mul, Measure.restrict_apply_univ]
  have h2' : ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂nuU = nuU S := by
    rw [lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact le_antisymm (by rw [← h1', ← h2']; exact h1) (by rw [← h1', ← h2']; exact h2)

-- ===== sec5_510446.lean =====
/-! ### Section 5: Exact densities of `λ`, `Re Tr(S S^†)`, and twisted trace `T` -/

/-- Monotone-union FTC for nonnegative derivatives on an open interval `(a, b)` with one-sided
limits `La` at `a⁺` and `Lb` at `b⁻`. Handles weakly singular endpoints without `IntegrableOn`. -/
private lemma setLIntegral_Ioo_of_hasDerivAt {a b La Lb : ℝ} (hab : a < b)
    {F f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Ioo a b))
    (ha : Tendsto F (𝓝[>] a) (𝓝 La))
    (hb : Tendsto F (𝓝[<] b) (𝓝 Lb)) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (Lb - La) := by
  let δ : ℕ → ℝ := fun n => (b - a) / (2 * (n + 2 : ℝ))
  have hδ_pos : ∀ n, 0 < δ n := fun n => by
    dsimp only [δ]; positivity
  have hδ_lt : ∀ n, a + δ n < b - δ n := fun n => by
    dsimp only [δ]
    have hn : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : (0 : ℝ) < n + 2 := by linarith
    have h1 : 2 * ((b - a) / (2 * (n + 2 : ℝ))) < b - a := by
      rw [show 2 * ((b - a) / (2 * (n + 2 : ℝ))) = (b - a) / (n + 2 : ℝ) by
        field_simp [hden.ne']]
      exact div_lt_self (by linarith) hn
    linarith
  have hδ_anti : Antitone δ := fun m n hmn => by
    dsimp only [δ]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 * (n + 2 : ℝ))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num)
    exact tendsto_const_nhds.div_atTop h1
  let s : ℕ → Set ℝ := fun n => Icc (a + δ n) (b - δ n)
  have hs_mono : Monotone s := fun m n hmn x hx =>
    ⟨by linarith [hδ_anti hmn, hx.1], by linarith [hδ_anti hmn, hx.2]⟩
  have hU : (⋃ n : ℕ, s n) = Ioo a b := by
    ext x; constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx1, hx2⟩
      exact ⟨by linarith [hδ_pos n], by linarith [hδ_pos n]⟩
    · intro ⟨hxa, hxb⟩
      have hpos : 0 < min (x - a) (b - x) := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := (hδ_tend.eventually (gt_mem_nhds hpos)).exists
      refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · linarith [lt_of_lt_of_le hn (min_le_left _ _)]
      · linarith [lt_of_lt_of_le hn (min_le_right _ _)]
  have hstep : ∀ n : ℕ,
      ∫⁻ x in s n, ENNReal.ofReal (f x) = ENNReal.ofReal (F (b - δ n) - F (a + δ n)) := by
    intro n
    have hsub : s n ⊆ Ioo a b := fun x hx =>
      ⟨by linarith [hδ_pos n, hx.1], by linarith [hδ_pos n, hx.2]⟩
    have hcont_n : ContinuousOn f (uIcc (a + δ n) (b - δ n)) := by
      rw [uIcc_of_le (hδ_lt n).le]; exact hf_cont.mono hsub
    have hint_n : IntervalIntegrable f volume (a + δ n) (b - δ n) :=
      hcont_n.intervalIntegrable
    have hftc : ∫ x in (a + δ n)..(b - δ n), f x = F (b - δ n) - F (a + δ n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (hsub (by rwa [uIcc_of_le (hδ_lt n).le] at hx))) hint_n
    rw [← hftc, intervalIntegral.integral_of_le (hδ_lt n).le]
    have hnn_n : 0 ≤ᵐ[volume.restrict (Ioc (a + δ n) (b - δ n))] f :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun x hx => hf_nn x (hsub ⟨hx.1.le, hx.2⟩))
    have hint_Ioc : IntegrableOn f (Ioc (a + δ n) (b - δ n)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_lt n).le).mp hint_n
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_n]
    refine setLIntegral_congr ?_
    exact Ioc_ae_eq_Icc.symm
  have htA : Tendsto (fun n => a + δ n) atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.add hδ_tend)
      (Eventually.of_forall fun n => show a < a + δ n by linarith [hδ_pos n])
  have htB : Tendsto (fun n => b - δ n) atTop (𝓝[<] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.sub hδ_tend)
      (Eventually.of_forall fun n => show b - δ n < b by linarith [hδ_pos n])
  have ht_lim : Tendsto (fun n => ENNReal.ofReal (F (b - δ n) - F (a + δ n))) atTop
      (𝓝 (ENNReal.ofReal (Lb - La))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hb.comp htB).sub (ha.comp htA))
  have hmono_int : Monotone (fun n => ∫⁻ x in s n, ENNReal.ofReal (f x)) :=
    fun m n hmn => lintegral_mono_set (hs_mono hmn)
  have hmono_val : Monotone (fun n => ENNReal.ofReal (F (b - δ n) - F (a + δ n))) := by
    intro m n hmn; dsimp only; rw [← hstep m, ← hstep n]; exact hmono_int hmn
  rw [← hU, setLIntegral_iUnion_of_directed _ hs_mono.directed_le]
  simp_rw [hstep]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) ht_lim

private noncomputable def hRho (x θ ρ : ℝ) : ℝ :=
  if 1 - ρ * Real.cos θ < x ∧ x < 1 - ρ * Real.cos θ + ρ ^ 2 / 2 then
    (Real.sqrt (2 * (x - (1 - ρ * Real.cos θ))))⁻¹
  else 0

private noncomputable def sMax (τ θ ρ : ℝ) : ℝ :=
  min 1 (Real.sqrt (max 0 (2 * (τ - (1 - ρ * Real.cos θ)) / ρ ^ 2)))

private lemma hRho_x_integral {τ θ ρ : ℝ}
    (hτl : -1 ≤ τ) (hθl : 0 < θ) (hθr : θ < Real.pi / 2)
    (hρl : 0 < ρ) (hρr : ρ < 2 * Real.cos θ) :
    ∫⁻ x in Ioo (-1) τ, ENNReal.ofReal (hRho x θ ρ) = ENNReal.ofReal (ρ * sMax τ θ ρ) := by
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθr⟩
  have hc_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  set t0 := 1 - ρ * Real.cos θ
  set t1 := t0 + ρ ^ 2 / 2
  have ht0_gt : -1 < t0 := by
    have : ρ * Real.cos θ < 2 * Real.cos θ * Real.cos θ :=
      mul_lt_mul_of_pos_right hρr hc_pos
    nlinarith [hc_le]
  have ht0_lt : t0 < t1 := by dsimp only [t1]; linarith [sq_pos_of_pos hρl]
  by_cases hle : τ ≤ t0
  · have hzero : ∀ x ∈ Ioo (-1) τ, ENNReal.ofReal (hRho x θ ρ) = 0 := fun x hx => by
      have : ¬(t0 < x ∧ x < t1) := fun h => by linarith [h.1, hx.2]
      simp [hRho, t0, t1, this]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero]
    simp only [lintegral_zero, sMax]
    have hneg : 2 * (τ - t0) / ρ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ρ)
    rw [max_eq_left hneg, Real.sqrt_zero, min_eq_right zero_le_one, mul_zero, ENNReal.ofReal_zero]
  · push_neg at hle
    set b := min τ t1
    have ht0b : t0 < b := lt_min hle ht0_lt
    have hsub : Ioo (-1) τ ∩ {x | t0 < x ∧ x < t1} = Ioo t0 b := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_setOf_eq, b, lt_min_iff]
      constructor
      · intro ⟨⟨_, hxτ⟩, hxt0, hxt1⟩; exact ⟨hxt0, hxτ, hxt1⟩
      · intro ⟨hxt0, hxτ, hxt1⟩; exact ⟨⟨by linarith, hxτ⟩, hxt0, hxt1⟩
    have hlhs : ∫⁻ x in Ioo (-1) τ, ENNReal.ofReal (hRho x θ ρ) =
        ∫⁻ x in Ioo t0 b, ENNReal.ofReal ((Real.sqrt (2 * (x - t0)))⁻¹) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext x
      by_cases hx : x ∈ Ioo t0 b
      · have hx' : x ∈ Ioo (-1) τ ∧ t0 < x ∧ x < t1 := by rw [← hsub] at hx; exact hx
        simp [hx, hx'.1, hRho, t0, t1, hx'.2]
      · simp only [Set.indicator_of_notMem hx]
        by_cases h1 : x ∈ Ioo (-1) τ
        · have h2 : ¬(t0 < x ∧ x < t1) := fun h => hx (by rw [← hsub]; exact ⟨h1, h⟩)
          simp [h1, hRho, t0, t1, h2]
        · simp [h1]
    rw [hlhs]
    have hftc := setLIntegral_Ioo_of_hasDerivAt ht0b
      (F := fun x => Real.sqrt (2 * (x - t0)))
      (f := fun x => (Real.sqrt (2 * (x - t0)))⁻¹)
      (La := 0) (Lb := Real.sqrt (2 * (b - t0)))
      (fun x hx => by
        have hpos : 0 < 2 * (x - t0) := by linarith [hx.1]
        have hlin : HasDerivAt (fun y : ℝ => 2 * (y - t0)) 2 x := by
          simpa using ((hasDerivAt_id x).sub_const t0).const_mul 2
        have h := (Real.hasDerivAt_sqrt hpos.ne').comp x hlin
        refine h.congr_deriv ?_; field_simp [Real.sqrt_ne_zero'.mpr hpos])
      (fun x hx => by positivity)
      (by
        intro x hx
        have hpos : 0 < 2 * (x - t0) := by linarith [hx.1]
        exact (ContinuousAt.inv₀
          (Real.continuous_sqrt.continuousAt.comp ((continuousAt_id.sub continuousAt_const).const_mul 2))
          (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt)
      (by
        have hc : Continuous (fun x : ℝ => Real.sqrt (2 * (x - t0))) :=
          Real.continuous_sqrt.comp (by fun_prop)
        simpa using (hc.tendsto t0).mono_left nhdsWithin_le_nhds)
      (by
        have hc : Continuous (fun x : ℝ => Real.sqrt (2 * (x - t0))) :=
          Real.continuous_sqrt.comp (by fun_prop)
        exact (hc.tendsto b).mono_left nhdsWithin_le_nhds)
    rw [hftc, sub_zero]
    congr 1
    simp only [sMax, b]
    have hnn : 0 ≤ 2 * (τ - t0) / ρ ^ 2 := div_nonneg (by linarith) (sq_nonneg ρ)
    rw [max_eq_right hnn, Real.sqrt_div (by linarith), Real.sqrt_sq hρl.le]
    by_cases hτt1 : τ ≤ t1
    · have hmin1 : min τ t1 = τ := min_eq_left hτt1
      have hle1 : Real.sqrt (2 * (τ - t0)) / ρ ≤ 1 := by
        rw [div_le_one hρl]
        calc Real.sqrt (2 * (τ - t0)) ≤ Real.sqrt (ρ ^ 2) :=
              Real.sqrt_le_sqrt (by dsimp only [t1] at hτt1; linarith)
          _ = ρ := Real.sqrt_sq hρl.le
      rw [hmin1, min_eq_right hle1, mul_div_cancel₀ _ hρl.ne']
    · push_neg at hτt1
      have hmin1 : min τ t1 = t1 := min_eq_right hτt1.le
      have hge1 : 1 ≤ Real.sqrt (2 * (τ - t0)) / ρ := by
        rw [one_le_div hρl]
        calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρl.le).symm
          _ ≤ Real.sqrt (2 * (τ - t0)) :=
              Real.sqrt_le_sqrt (by dsimp only [t1] at hτt1; linarith)
      rw [hmin1, min_eq_left hge1, mul_one, show 2 * (t1 - t0) = ρ ^ 2 by dsimp only [t1]; ring,
        Real.sqrt_sq hρl.le]

private noncomputable def rhoInt (x θ : ℝ) : ℝ :=
  let α := 1 - x; let c := Real.cos θ
  (if α / 2 < c ^ 2 then 2 * Real.sqrt (c ^ 2 - α / 2) / c else 0) -
  (if 2 * α < c ^ 2 then 2 * Real.sqrt (c ^ 2 - 2 * α) / c else 0)

private lemma hRho_rho_integral {x θ : ℝ}
    (hxl : -1 < x) (hxr : x < 1) (hθl : 0 < θ) (hθr : θ < Real.pi / 2) :
    ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ) = ENNReal.ofReal (rhoInt x θ) := by
  set α := 1 - x; set c := Real.cos θ
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθr⟩
  have hsub_ftc : ∀ u v : ℝ, α / c ≤ u → u < v →
      ∫⁻ ρ in Ioo u v, ENNReal.ofReal ((Real.sqrt (2 * (ρ * c - α)))⁻¹) =
        ENNReal.ofReal (Real.sqrt (2 * (v * c - α)) / c - Real.sqrt (2 * (u * c - α)) / c) := by
    intro u v hu huv
    refine setLIntegral_Ioo_of_hasDerivAt huv
      (F := fun ρ => Real.sqrt (2 * (ρ * c - α)) / c)
      (f := fun ρ => (Real.sqrt (2 * (ρ * c - α)))⁻¹)
      (fun ρ hρ => by
        have hpos : 0 < 2 * (ρ * c - α) := by
          have : α ≤ u * c := (div_le_iff₀ hc_pos).mp hu
          nlinarith [hρ.1]
        have hlin : HasDerivAt (fun y : ℝ => 2 * (y * c - α)) (2 * c) ρ := by
          simpa [mul_assoc] using (((hasDerivAt_id ρ).mul_const c).sub_const α).const_mul 2
        have h := ((Real.hasDerivAt_sqrt hpos.ne').comp ρ hlin).div_const c
        refine h.congr_deriv ?_; field_simp [Real.sqrt_ne_zero'.mpr hpos, hc_pos.ne'])
      (fun ρ hρ => by positivity)
      (fun ρ hρ => by
        have hpos : 0 < 2 * (ρ * c - α) := by
          have : α ≤ u * c := (div_le_iff₀ hc_pos).mp hu
          nlinarith [hρ.1]
        exact (ContinuousAt.inv₀
          (Real.continuous_sqrt.continuousAt.comp (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).const_mul 2))
          (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt)
      (by
        have hcont : Continuous (fun ρ : ℝ => Real.sqrt (2 * (ρ * c - α)) / c) :=
          (Real.continuous_sqrt.comp (by fun_prop)).div_const c
        exact (hcont.tendsto u).mono_left nhdsWithin_le_nhds)
      (by
        have hcont : Continuous (fun ρ : ℝ => Real.sqrt (2 * (ρ * c - α)) / c) :=
          (Real.continuous_sqrt.comp (by fun_prop)).div_const c
        exact (hcont.tendsto v).mono_left nhdsWithin_le_nhds)
  by_cases h1 : c ^ 2 ≤ α / 2
  · have hzero : ∀ ρ ∈ Ioo 0 (2 * c), ENNReal.ofReal (hRho x θ ρ) = 0 := fun ρ hρ => by
      have : ¬(1 - ρ * c < x ∧ x < 1 - ρ * c + ρ ^ 2 / 2) := fun h => by
        have h1' : α < ρ * c := by dsimp only [α]; linarith [h.1]
        have h2' : 2 * c ^ 2 ≤ α := by linarith
        nlinarith [hρ.2, hc_pos]
      simp [hRho, show Real.cos θ = c from rfl, this]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero]
    simp [rhoInt, α, c, not_lt.mpr h1, not_lt.mpr (by linarith : c ^ 2 ≤ 2 * α)]
  · push_neg at h1
    have hlo_lt_hi : α / c < 2 * c := (div_lt_iff₀ hc_pos).mpr (by nlinarith)
    have hF_hi : Real.sqrt (2 * (2 * c * c - α)) / c = 2 * Real.sqrt (c ^ 2 - α / 2) / c := by
      congr 1; rw [show 2 * (2 * c * c - α) = 4 * (c ^ 2 - α / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hF_lo : Real.sqrt (2 * (α / c * c - α)) / c = 0 := by
      rw [div_mul_cancel₀ _ hc_pos.ne', sub_self, mul_zero, Real.sqrt_zero, zero_div]
    by_cases h2 : c ^ 2 ≤ 2 * α
    · -- Single interval Ioo (α / c) (2 * c), minus at most {c}
      have hae : (fun ρ => ENNReal.ofReal (hRho x θ ρ)) =ᵐ[volume.restrict (Ioo 0 (2 * c))]
          (Ioo (α / c) (2 * c)).indicator (fun ρ => ENNReal.ofReal ((Real.sqrt (2 * (ρ * c - α)))⁻¹)) := by
        refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
        have hne : ∀ᵐ ρ : ℝ ∂volume, ρ ≠ c := by
          rw [ae_iff]; simp
        filter_upwards [hne] with ρ hρne hρmem
        have hdisc : 0 < (ρ - c) ^ 2 + (2 * α - c ^ 2) := by
          have : 0 < (ρ - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hρne)
          linarith
        have htop : x < 1 - ρ * c + ρ ^ 2 / 2 := by dsimp only [α] at hdisc; linarith
        by_cases hlo : α / c < ρ
        · have hlow : 1 - ρ * c < x := by
            have := (div_lt_iff₀ hc_pos).mp hlo; dsimp only [α] at this; linarith
          simp only [hRho, show Real.cos θ = c from rfl, hlow, htop, and_self, ↓reduceIte,
            Set.indicator_of_mem (show ρ ∈ Ioo (α / c) (2 * c) from ⟨hlo, hρmem.2⟩),
            show x - (1 - ρ * c) = ρ * c - α by dsimp only [α]; ring]
        · have hlow : ¬(1 - ρ * c < x) := fun h => hlo ((div_lt_iff₀ hc_pos).mpr (by dsimp only [α]; linarith))
          simp only [hRho, show Real.cos θ = c from rfl, hlow, false_and, ↓reduceIte, ENNReal.ofReal_zero,
            Set.indicator_of_notMem (show ρ ∉ Ioo (α / c) (2 * c) from fun h => hlo h.1)]
      rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_left (show Ioo (α / c) (2 * c) ⊆ Ioo 0 (2 * c) from
          fun ρ hρ => ⟨lt_trans (div_pos hα_pos hc_pos) hρ.1, hρ.2⟩),
        hsub_ftc (α / c) (2 * c) le_rfl hlo_lt_hi, hF_hi, hF_lo, sub_zero]
      simp [rhoInt, α, c, h1, not_lt.mpr h2]
    · push_neg at h2
      -- Two disjoint intervals Ioo (α/c) (c - δ) and Ioo (c + δ) (2*c)
      set δ := Real.sqrt (c ^ 2 - 2 * α)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
      have hδ_sq : δ ^ 2 = c ^ 2 - 2 * α := Real.sq_sqrt (by linarith)
      have hδ_lt_c : δ < c := by nlinarith [hα_pos]
      have hlo_lt_m : α / c < c - δ := by
        rw [div_lt_iff₀ hc_pos]
        have hpos_rhs : 0 < c ^ 2 - α := by linarith
        nlinarith [hα_pos, hδ_pos, hδ_sq, sq_nonneg α]
      have hm_lt_p : c - δ < c + δ := by linarith
      have hp_lt_hi : c + δ < 2 * c := by linarith
      let s1 := Ioo (α / c) (c - δ)
      let s2 := Ioo (c + δ) (2 * c)
      have hdisj : Disjoint s1 s2 := Set.disjoint_iff.mpr fun ρ ⟨hρ1, hρ2⟩ => by linarith [hρ1.2, hρ2.1]
      have hsub12 : s1 ∪ s2 ⊆ Ioo 0 (2 * c) := fun ρ hρ => by
        rcases hρ with hρ | hρ
        · exact ⟨lt_trans (div_pos hα_pos hc_pos) hρ.1, by linarith [hρ.2]⟩
        · exact ⟨by linarith [hρ.1], hρ.2⟩
      have heq_ind : ∀ ρ ∈ Ioo 0 (2 * c),
          ENNReal.ofReal (hRho x θ ρ) =
            (s1 ∪ s2).indicator (fun ρ => ENNReal.ofReal ((Real.sqrt (2 * (ρ * c - α)))⁻¹)) ρ := by
        intro ρ hρ
        have hiff : (1 - ρ * c < x ∧ x < 1 - ρ * c + ρ ^ 2 / 2) ↔ ρ ∈ s1 ∪ s2 := by
          simp only [s1, s2, mem_union, mem_Ioo]
          constructor
          · intro ⟨hlo, hhi⟩
            have h1' : α / c < ρ := (div_lt_iff₀ hc_pos).mpr (by dsimp only [α]; linarith)
            have hsq : δ ^ 2 < (ρ - c) ^ 2 := by dsimp only [α] at hδ_sq; linarith
            have habs : δ < |ρ - c| := by
              nlinarith [abs_nonneg (ρ - c), sq_abs (ρ - c), hδ_pos]
            rcases lt_abs.mp habs with hp | hm
            · right; exact ⟨by linarith, hρ.2⟩
            · left; exact ⟨h1', by linarith⟩
          · intro hmem
            rcases hmem with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · refine ⟨by have := (div_lt_iff₀ hc_pos).mp h1'; dsimp only [α] at this; linarith, ?_⟩
              have hsq : δ ^ 2 < (c - ρ) ^ 2 := by nlinarith
              dsimp only [α] at hδ_sq; linarith
            · refine ⟨by have := (div_lt_iff₀ hc_pos).mp (by linarith : α / c < ρ); dsimp only [α] at this; linarith, ?_⟩
              have hsq : δ ^ 2 < (ρ - c) ^ 2 := by nlinarith
              dsimp only [α] at hδ_sq; linarith
        by_cases hm : ρ ∈ s1 ∪ s2
        · have h' := hiff.mpr hm
          simp only [hRho, show Real.cos θ = c from rfl, h', and_self, ↓reduceIte, Set.indicator_of_mem hm,
            show x - (1 - ρ * c) = ρ * c - α by dsimp only [α]; ring]
        · have h' : ¬(1 - ρ * c < x ∧ x < 1 - ρ * c + ρ ^ 2 / 2) := mt hiff.mp hm
          simp only [hRho, show Real.cos θ = c from rfl, h', ↓reduceIte, ENNReal.ofReal_zero,
            Set.indicator_of_notMem hm]
      rw [setLIntegral_congr_fun measurableSet_Ioo heq_ind,
        setLIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
        inter_eq_self_of_subset_left hsub12,
        lintegral_union measurableSet_Ioo hdisj,
        hsub_ftc (α / c) (c - δ) le_rfl hlo_lt_m,
        hsub_ftc (c + δ) (2 * c) (by linarith) hp_lt_hi,
        hF_lo, hF_hi, sub_zero]
      have hFm : Real.sqrt (2 * ((c - δ) * c - α)) / c = (c - δ) / c := by
        congr 1; rw [show 2 * ((c - δ) * c - α) = (c - δ) ^ 2 by linarith [hδ_sq],
          Real.sqrt_sq (by linarith)]
      have hFp : Real.sqrt (2 * ((c + δ) * c - α)) / c = (c + δ) / c := by
        congr 1; rw [show 2 * ((c + δ) * c - α) = (c + δ) ^ 2 by linarith [hδ_sq],
          Real.sqrt_sq (by linarith)]
      rw [hFm, hFp]
      have hnn1 : 0 ≤ (c - δ) / c := div_nonneg (by linarith) hc_pos.le
      have hnn2 : 0 ≤ 2 * Real.sqrt (c ^ 2 - α / 2) / c - (c + δ) / c := by
        have : (c + δ) ^ 2 ≤ 4 * (c ^ 2 - α / 2) := by linarith [hδ_sq, sq_nonneg (c - δ)]
        have : c + δ ≤ 2 * Real.sqrt (c ^ 2 - α / 2) := by
          calc c + δ = Real.sqrt ((c + δ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (4 * (c ^ 2 - α / 2)) := Real.sqrt_le_sqrt this
            _ = 2 * Real.sqrt (c ^ 2 - α / 2) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
        linarith [div_le_div_of_nonneg_right this hc_pos.le]
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1; simp only [rhoInt, α, c, h1, h2, ↓reduceIte, δ]; ring

private lemma theta_key_integral {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ θ in Ioo 0 (Real.pi / 2),
      ENNReal.ofReal (if a < Real.cos θ ^ 2 then 2 * Real.sqrt (Real.cos θ ^ 2 - a) / Real.cos θ else 0) =
      ENNReal.ofReal (Real.pi * (1 - Real.sqrt a)) := by
  set b := Real.arccos (Real.sqrt a)
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsqa_lt : Real.sqrt a < 1 := by
    calc Real.sqrt a < Real.sqrt 1 := Real.sqrt_lt_sqrt ha0.le ha1
      _ = 1 := Real.sqrt_one
  have hb_pos : 0 < b := Real.arccos_pos.mpr hsqa_lt
  have hb_lt : b < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hsqa_pos
  have hcos_b : Real.cos b = Real.sqrt a := Real.cos_arccos (by linarith) hsqa_lt.le
  have hsin_b : Real.sin b = Real.sqrt (1 - a) := by
    have hnn : 0 ≤ Real.sin b := Real.sin_nonneg_of_mem_Icc ⟨hb_pos.le, by linarith [Real.pi_pos]⟩
    have hsq : Real.sin b ^ 2 = 1 - a := by
      have := Real.sin_sq_add_cos_sq b; rw [hcos_b, Real.sq_sqrt ha0.le] at this; linarith
    rw [← Real.sqrt_sq hnn, hsq]
  have hiff : ∀ θ ∈ Ioo 0 (Real.pi / 2), a < Real.cos θ ^ 2 ↔ θ ∈ Ioo 0 b := by
    intro θ ⟨hθ0, hθp⟩
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθp⟩
    constructor
    · intro h
      have hgt : Real.sqrt a < Real.cos θ := by
        nlinarith [Real.sq_sqrt ha0.le, hsqa_pos]
      refine ⟨hθ0, ?_⟩
      by_contra hge; push_neg at hge
      have := Real.strictAntiOn_cos ⟨hb_pos.le, by linarith [Real.pi_pos]⟩ ⟨hθ0.le, by linarith [Real.pi_pos]⟩
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [hcos_b] at hgt; exact lt_irrefl _ hgt
      · linarith [this hlt, hcos_b]
    · intro ⟨_, hθb⟩
      have hlt := Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.pi_pos]⟩ ⟨hb_pos.le, by linarith [Real.pi_pos]⟩ hθb
      rw [hcos_b] at hlt
      nlinarith [Real.sq_sqrt ha0.le, hsqa_pos]
  have hlhs : ∫⁻ θ in Ioo 0 (Real.pi / 2),
      ENNReal.ofReal (if a < Real.cos θ ^ 2 then 2 * Real.sqrt (Real.cos θ ^ 2 - a) / Real.cos θ else 0) =
      ∫⁻ θ in Ioo 0 b, ENNReal.ofReal (2 * Real.sqrt (Real.cos θ ^ 2 - a) / Real.cos θ) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext θ
    by_cases hθ : θ ∈ Ioo 0 (Real.pi / 2)
    · by_cases hlt : θ ∈ Ioo 0 b
      · simp [hθ, hlt, (hiff θ hθ).mpr hlt]
      · simp [hθ, hlt, mt (hiff θ hθ).mp hlt]
    · have : θ ∉ Ioo 0 b := fun h => hθ ⟨h.1, lt_trans h.2 hb_lt⟩
      simp [hθ, this]
  rw [hlhs]
  let F : ℝ → ℝ := fun θ =>
    2 * (Real.arcsin (Real.sin θ / Real.sqrt (1 - a)) -
      Real.sqrt a * Real.arctan (Real.sqrt a * Real.sin θ / Real.sqrt (Real.cos θ ^ 2 - a)))
  have hsq1a_pos : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hftc := setLIntegral_Ioo_of_hasDerivAt hb_pos (F := F)
    (f := fun θ => 2 * Real.sqrt (Real.cos θ ^ 2 - a) / Real.cos θ)
    (La := 0) (Lb := Real.pi * (1 - Real.sqrt a))
    (fun θ hθ => by
      have hθp : θ < Real.pi / 2 := lt_trans hθ.2 hb_lt
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθp⟩
      have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
      have hca : 0 < Real.cos θ ^ 2 - a := by
        have := (hiff θ ⟨hθ.1, hθp⟩).mpr hθ; linarith
      set r := Real.sqrt (Real.cos θ ^ 2 - a)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hca
      have hr_sq : r ^ 2 = Real.cos θ ^ 2 - a := Real.sq_sqrt hca.le
      have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hs_lt : Real.sin θ / Real.sqrt (1 - a) < 1 := by
        rw [div_lt_one hsq1a_pos]
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - a)]
      have hs_gt : -1 < Real.sin θ / Real.sqrt (1 - a) :=
        lt_trans (by norm_num) (div_pos hs_pos hsq1a_pos)
      have hd1 : HasDerivAt (fun t => Real.arcsin (Real.sin t / Real.sqrt (1 - a)))
          (Real.cos θ / r) θ := by
        have hin := (Real.hasDerivAt_sin θ).div_const (Real.sqrt (1 - a))
        have h := (Real.hasDerivAt_arcsin hs_gt.ne' hs_lt.ne).comp θ hin
        refine h.congr_deriv ?_
        have hsqrt_eq : Real.sqrt (1 - (Real.sin θ / Real.sqrt (1 - a)) ^ 2) = r / Real.sqrt (1 - a) := by
          rw [show 1 - (Real.sin θ / Real.sqrt (1 - a)) ^ 2 = (Real.cos θ ^ 2 - a) / (1 - a) by
            rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp [show 1 - a ≠ 0 by linarith]; linarith,
            Real.sqrt_div hca.le]
        rw [hsqrt_eq]; field_simp [hsq1a_pos.ne', hr_pos.ne']
      have hd_r : HasDerivAt (fun t => Real.sqrt (Real.cos t ^ 2 - a))
          (-(Real.cos θ * Real.sin θ) / r) θ := by
        have hpow : HasDerivAt (fun t => Real.cos t ^ 2 - a) (2 * Real.cos θ * (-Real.sin θ)) θ := by
          simpa [mul_assoc] using ((Real.hasDerivAt_cos θ).pow 2).sub_const a
        have h := (Real.hasDerivAt_sqrt hca.ne').comp θ hpow
        refine h.congr_deriv ?_; field_simp [hr_pos.ne']; ring
      have hd_q : HasDerivAt (fun t => Real.sqrt a * Real.sin t / Real.sqrt (Real.cos t ^ 2 - a))
          (Real.sqrt a * Real.cos θ * (1 - a) / r ^ 3) θ := by
        have hnum := (Real.hasDerivAt_sin θ).const_mul (Real.sqrt a)
        have h := hnum.div hd_r hr_pos.ne'
        refine h.congr_deriv ?_
        field_simp [hr_pos.ne']
        nlinarith [hr_sq, hcs]
      have hd2 : HasDerivAt (fun t => Real.sqrt a * Real.arctan (Real.sqrt a * Real.sin t / Real.sqrt (Real.cos t ^ 2 - a)))
          (a / (Real.cos θ * r)) θ := by
        have h := ((Real.hasDerivAt_arctan _).comp θ hd_q).const_mul (Real.sqrt a)
        refine h.congr_deriv ?_
        have hden : 1 + (Real.sqrt a * Real.sin θ / r) ^ 2 = Real.cos θ ^ 2 * (1 - a) / r ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt ha0.le]; field_simp [hr_pos.ne']
          nlinarith [hr_sq, hcs]
        rw [hden]; field_simp [hr_pos.ne', hc_pos.ne', show 1 - a ≠ 0 by linarith]
        nlinarith [Real.sq_sqrt ha0.le]
      refine ((hd1.sub hd2).const_mul 2).congr_deriv ?_
      field_simp [hc_pos.ne', hr_pos.ne']; nlinarith [hr_sq])
    (fun θ hθ => by
      have hθp : θ < Real.pi / 2 := lt_trans hθ.2 hb_lt
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθp⟩
      positivity)
    (fun θ hθ => by
      have hθp : θ < Real.pi / 2 := lt_trans hθ.2 hb_lt
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθp⟩
      exact (ContinuousAt.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
        Real.continuous_cos.continuousAt hc_pos.ne').continuousWithinAt)
    (by
      have hcont : ContinuousAt F 0 := by
        have h1 : (0 : ℝ) < Real.cos 0 ^ 2 - a := by simp; linarith
        refine continuousAt_const.mul (ContinuousAt.sub ?_ (continuousAt_const.mul ?_))
        · exact Real.continuous_arcsin.continuousAt.comp (by fun_prop)
        · exact Real.continuous_arctan.continuousAt.comp
            (ContinuousAt.div (by fun_prop)
              (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) (Real.sqrt_ne_zero'.mpr h1))
      have hF0 : F 0 = 0 := by simp [F]
      have hlim : Tendsto F (𝓝 0) (𝓝 (F 0)) := hcont.tendsto
      rw [hF0] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds)
    (by
      have ht_sin : Tendsto (fun θ => Real.sin θ / Real.sqrt (1 - a)) (𝓝[<] b) (𝓝 1) := by
        have hb1 : Real.sin b / Real.sqrt (1 - a) = 1 := by rw [hsin_b, div_self hsq1a_pos.ne']
        have hlim : Tendsto (fun θ => Real.sin θ / Real.sqrt (1 - a)) (𝓝 b) (𝓝 (Real.sin b / Real.sqrt (1 - a))) :=
          (Real.continuous_sin.tendsto b).div_const (Real.sqrt (1 - a))
        rw [hb1] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      have ht1 : Tendsto (fun θ => Real.arcsin (Real.sin θ / Real.sqrt (1 - a))) (𝓝[<] b)
          (𝓝 (Real.pi / 2)) := by
        rw [← Real.arcsin_one]
        exact (Real.continuous_arcsin.tendsto 1).comp ht_sin
      have ht_den : Tendsto (fun θ => Real.sqrt (Real.cos θ ^ 2 - a)) (𝓝[<] b) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun θ => Real.sqrt (Real.cos θ ^ 2 - a)) :=
            Real.continuous_sqrt.comp (by fun_prop)
          have h0 : Real.sqrt (Real.cos b ^ 2 - a) = 0 := by
            rw [hcos_b, Real.sq_sqrt ha0.le, sub_self, Real.sqrt_zero]
          rw [← h0]; exact (hc.tendsto b).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hb_pos] with θ hθ
          exact Real.sqrt_pos.mpr (by linarith [(hiff θ ⟨hθ.1, lt_trans hθ.2 hb_lt⟩).mpr hθ])
      have ht_num : Tendsto (fun θ => Real.sqrt a * Real.sin θ) (𝓝[<] b)
          (𝓝 (Real.sqrt a * Real.sqrt (1 - a))) := by
        rw [← hsin_b]
        exact ((Real.continuous_sin.const_mul _).tendsto b).mono_left nhdsWithin_le_nhds
      have ht_top : Tendsto (fun θ => Real.sqrt a * Real.sin θ / Real.sqrt (Real.cos θ ^ 2 - a))
          (𝓝[<] b) atTop :=
        Filter.Tendsto.pos_mul_atTop (mul_pos hsqa_pos hsq1a_pos) ht_num
          (tendsto_inv_nhdsGT_zero.comp ht_den)
      have ht2 : Tendsto (fun θ => Real.sqrt a * Real.arctan
          (Real.sqrt a * Real.sin θ / Real.sqrt (Real.cos θ ^ 2 - a)))
          (𝓝[<] b) (𝓝 (Real.sqrt a * (Real.pi / 2))) :=
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht_top).const_mul _
      have hlim : 2 * (Real.pi / 2 - Real.sqrt a * (Real.pi / 2)) = Real.pi * (1 - Real.sqrt a) := by ring
      rw [← hlim]
      exact (ht1.sub ht2).const_mul 2)
  simpa using hftc

private lemma rhoInt_theta_integral {x : ℝ} (hxl : -1 < x) (hxr : x < 1) :
    ENNReal.ofReal (2 / Real.pi) * ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (rhoInt x θ) =
      ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x) := by
  set α := 1 - x
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 2 := by dsimp only [α]; linarith
  let f1 : ℝ → ℝ := fun θ =>
    if α / 2 < Real.cos θ ^ 2 then 2 * Real.sqrt (Real.cos θ ^ 2 - α / 2) / Real.cos θ else 0
  let f2 : ℝ → ℝ := fun θ =>
    if 2 * α < Real.cos θ ^ 2 then 2 * Real.sqrt (Real.cos θ ^ 2 - 2 * α) / Real.cos θ else 0
  have hf1_eq : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f1 θ) =
      ENNReal.ofReal (Real.pi * (1 - Real.sqrt (α / 2))) :=
    theta_key_integral (by linarith) (by linarith)
  have hf_meas : ∀ a : ℝ, Measurable (fun θ : ℝ =>
      if a < Real.cos θ ^ 2 then 2 * Real.sqrt (Real.cos θ ^ 2 - a) / Real.cos θ else 0) :=
    fun a => Measurable.ite (isOpen_lt continuous_const (Real.continuous_cos.pow 2)).measurableSet
      (by fun_prop) measurable_const
  by_cases hhalf : x < 1 / 2
  · have h2α : 1 ≤ 2 * α := by dsimp only [α]; linarith
    have heq : ∀ θ ∈ Ioo 0 (Real.pi / 2), rhoInt x θ = f1 θ := fun θ _ => by
      have : ¬(2 * α < Real.cos θ ^ 2) := by nlinarith [Real.cos_sq_le_one θ]
      simp [rhoInt, f1, α, this]
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => congrArg ENNReal.ofReal (heq θ hθ)),
      hf1_eq, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    congr 1
    simp only [OMA.S_mo_510446_c2.pdfT, hxl, hhalf, and_self, ↓reduceIte, α]
    have hsq : 2 * Real.sqrt ((1 - x) / 2) = Real.sqrt (2 * (1 - x)) := by
      calc 2 * Real.sqrt ((1 - x) / 2) = Real.sqrt 4 * Real.sqrt ((1 - x) / 2) := by norm_num
        _ = Real.sqrt (4 * ((1 - x) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * (1 - x)) := by congr 1; ring
    field_simp [Real.pi_ne_zero]; linarith [hsq]
  · push_neg at hhalf
    by_cases heq_half : x = 1 / 2
    · have h2α_eq : 2 * α = 1 := by dsimp only [α]; linarith
      have heq : ∀ θ ∈ Ioo 0 (Real.pi / 2), rhoInt (1 / 2) θ = f1 θ := fun θ _ => by
        have h1' : ¬(2 * (1 - (1 / 2 : ℝ)) < Real.cos θ ^ 2) := by
          rw [show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num]; linarith [Real.cos_sq_le_one θ]
        have hα_half : α = 1 - (1 / 2 : ℝ) := by dsimp only [α]; rw [heq_half]
        dsimp only [rhoInt, f1]
        rw [hα_half, if_neg h1', sub_zero]
      have hcongr_half : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (rhoInt x θ) =
          ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f1 θ) :=
        setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => by
          have : rhoInt x θ = rhoInt (1 / 2) θ := congrArg (fun t => rhoInt t θ) heq_half
          rw [this, heq θ hθ]
      rw [hcongr_half, hf1_eq, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
      congr 1
      have hpdf : OMA.S_mo_510446_c2.pdfT x = Real.sqrt (2 * (1 - x)) := by
        rw [heq_half]; simp only [OMA.S_mo_510446_c2.pdfT]; norm_num
      dsimp only [α]
      rw [show (1 - x) / 2 = (1 / 2 : ℝ) ^ 2 by linarith,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
          hpdf, show 2 * (1 - x) = 1 by linarith, Real.sqrt_one]
      field_simp [Real.pi_ne_zero]; norm_num
    · have hgt_half : 1 / 2 < x := lt_of_le_of_ne hhalf (Ne.symm heq_half)
      have h2α_lt : 2 * α < 1 := by dsimp only [α]; linarith
      have hf2_eq : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f2 θ) =
          ENNReal.ofReal (Real.pi * (1 - Real.sqrt (2 * α))) :=
        theta_key_integral (by linarith) h2α_lt
      have hsum_pt : ∀ θ ∈ Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (rhoInt x θ) + ENNReal.ofReal (f2 θ) = ENNReal.ofReal (f1 θ) := by
        intro θ ⟨hθ0, hθp⟩
        have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθp⟩
        have hnn_r : 0 ≤ rhoInt x θ := by
          dsimp only [rhoInt, α]
          split_ifs with ha hb hb
          · apply sub_nonneg.mpr
            apply div_le_div_of_nonneg_right _ hc_pos.le
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
          · rw [sub_zero]; exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hc_pos.le
          · exfalso; linarith
          · norm_num
        have hnn_2 : 0 ≤ f2 θ := by dsimp only [f2]; split_ifs <;> positivity
        rw [← ENNReal.ofReal_add hnn_r hnn_2]
        congr 1; simp [rhoInt, f1, f2, α]
      have hadd' : (∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (rhoInt x θ)) +
          (∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f2 θ)) =
          ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f1 θ) := by
        rw [← lintegral_add_left' (by
          change AEMeasurable (fun θ => ENNReal.ofReal (f1 θ - f2 θ)) _
          exact (ENNReal.continuous_ofReal.measurable.comp ((hf_meas _).sub (hf_meas _))).aemeasurable)]
        exact setLIntegral_congr_fun measurableSet_Ioo hsum_pt
      have hdiff : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (rhoInt x θ) =
          ENNReal.ofReal (Real.pi * (Real.sqrt (2 * α) - Real.sqrt (α / 2))) := by
        have hf2_fin : ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (f2 θ) ≠ ⊤ := by
          rw [hf2_eq]; exact ENNReal.ofReal_ne_top
        have hsub := ENNReal.eq_sub_of_add_eq hf2_fin hadd'
        rw [hsub, hf1_eq, hf2_eq, ← ENNReal.ofReal_sub _
          (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (by
            calc Real.sqrt (2 * α) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2α_lt.le
              _ = 1 := Real.sqrt_one)))]
        congr 1; ring
      rw [hdiff, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
      congr 1
      have hnot : ¬(-1 < x ∧ x < 1 / 2) := fun h => by linarith
      simp only [OMA.S_mo_510446_c2.pdfT, hnot, ↓reduceIte, hhalf, hxr, and_self, α]
      have hsq : 2 * Real.sqrt ((1 - x) / 2) = Real.sqrt (2 * (1 - x)) := by
        calc 2 * Real.sqrt ((1 - x) / 2) = Real.sqrt 4 * Real.sqrt ((1 - x) / 2) := by norm_num
          _ = Real.sqrt (4 * ((1 - x) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * (1 - x)) := by congr 1; ring
      field_simp [Real.pi_ne_zero]; linarith [hsq]

-- ===== sec4i_end_510446.lean =====
/-! ### Section 4i: Takagi Tonelli, monotone `Iic`, exact laws of `λ`, `Tr(S S†)`, `T`, and `OMA.solution` -/

private lemma coeSym_fromMat_meas :
    letI : MeasurableSpace U3 := borel U3
    Measurable (fun V : U3 => fromMat (OMA.S_mo_510446_c2.coeSym V)) := by
  let _ : MeasurableSpace U3 := borel U3
  have _ : BorelSpace U3 := ⟨rfl⟩
  have hV : ∀ a b : Fin 3, Continuous (fun V : U3 => V.1 a b) := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  refine Continuous.measurable ?_
  rw [continuous_pi_iff]; intro i
  fin_cases i <;>
    simp only [fromMat, OMA.S_mo_510446_c2.coeSym, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons] <;>
    repeat' (first | apply Continuous.add | apply Continuous.mul | exact hV _ _)

private lemma coeSym_map_eq_nuU :
    letI : MeasurableSpace U3 := borel U3
    ∀ μ : Measure U3, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      μ.map (fun V => fromMat (OMA.S_mo_510446_c2.coeSym V)) = nuU := by
  let _ : MeasurableSpace U3 := borel U3
  have _ : BorelSpace U3 := ⟨rfl⟩
  intro μ hprob hleft
  haveI : IsProbabilityMeasure nuU := isProb_nuU
  have hright := haar_exists_and_right_inv.2 μ hprob hleft
  have hf_m : Measurable (fun V : U3 => fromMat (OMA.S_mo_510446_c2.coeSym V)) :=
    coeSym_fromMat_meas
  have hact_m : Measurable (fun p : U3 × (Fin 6 → ℂ) => LW_C p.1.1 p.2) := by
    have hfst : Continuous (fun p : U3 × (Fin 6 → ℂ) => p.1.1) :=
      (continuous_subtype_val : Continuous (Subtype.val : U3 → Matrix (Fin 3) (Fin 3) ℂ)).comp
        (continuous_fst : Continuous fun p : U3 × (Fin 6 → ℂ) => p.1)
    have hV : ∀ a b : Fin 3, Continuous (fun p : U3 × (Fin 6 → ℂ) => p.1.1 a b) := fun a b =>
      (continuous_apply b).comp ((continuous_apply a).comp hfst)
    have hz : ∀ j : Fin 6, Continuous (fun p : U3 × (Fin 6 → ℂ) => p.2 j) := fun j =>
      (continuous_apply j).comp (continuous_snd : Continuous fun p : U3 × (Fin 6 → ℂ) => p.2)
    refine Continuous.measurable ?_
    rw [continuous_pi_iff]; intro i
    fin_cases i <;>
      simp only [LW_C, LinearMap.coe_mk, AddHom.coe_mk, fromMat, toMat, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] <;>
      repeat' (first | apply Continuous.add | apply Continuous.mul | exact hV _ _ | exact hz _)
  have hnu_U : ∀ᵐ z ∂nuU, toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [ae_iff]
    simp only [nuU, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
    right
    have hm_u : MeasurableSet {z : Fin 6 → ℂ | ¬(toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)} := by
      have hc : Continuous (fun z : Fin 6 → ℂ => toMat z * star (toMat z)) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, toMat, Matrix.of_apply]
        fun_prop
      have heq_set : {z : Fin 6 → ℂ | ¬(toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)} =
          {z : Fin 6 → ℂ | toMat z * star (toMat z) = 1}ᶜ := by
        ext z; simp [Matrix.mem_unitaryGroup_iff]
      rw [heq_set]
      exact (isClosed_eq hc (continuous_const (y := (1 : Matrix (Fin 3) (Fin 3) ℂ)))).measurableSet.compl
    change ((volume.restrict Ω).map symVec) {z | ¬(toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)} = 0
    rw [Measure.map_apply symVec_cont.measurable hm_u]
    have hempty : Ω ∩ symVec ⁻¹' {z | ¬(toMat z ∈ Matrix.unitaryGroup (Fin 3) ℂ)} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hx; exact symVec_mem_unitary hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.1.le
    rw [Measure.restrict_apply' isOpen_Ω.measurableSet, inter_comm, hempty, measure_empty]
  ext S hS
  rw [Measure.map_apply hf_m hS]
  have hind : Measurable (S.indicator (fun _ : Fin 6 → ℂ => (1 : ℝ≥0∞))) := measurable_const.indicator hS
  symm
  calc nuU S = ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂nuU := by
        rw [lintegral_indicator hS, setLIntegral_one]
    _ = ∫⁻ V : U3, ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C V.1 z) ∂nuU ∂μ := by
        have hinv : ∀ V : U3, ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C V.1 z) ∂nuU =
            ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂nuU := by
          intro V
          have hmV : Measurable (LW_C V.1) := (LW_C V.1).toContinuousLinearMap.measurable
          have := lintegral_map hind hmV (μ := nuU)
          rw [nuU_map_LW_eq_nuU V.2] at this
          exact this.symm
        simp_rw [hinv, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ z, ∫⁻ V : U3, S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C V.1 z) ∂μ ∂nuU := by
        have hswap_m : AEMeasurable (Function.uncurry fun (V : U3) (z : Fin 6 → ℂ) =>
            S.indicator (fun _ => (1 : ℝ≥0∞)) (LW_C V.1 z)) (μ.prod nuU) := (hind.comp hact_m).aemeasurable
        exact lintegral_lintegral_swap hswap_m
    _ = ∫⁻ _z, ∫⁻ V : U3, S.indicator (fun _ => (1 : ℝ≥0∞)) (fromMat (OMA.S_mo_510446_c2.coeSym V)) ∂μ ∂nuU := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnu_U] with z hzU
        obtain ⟨W, hW, hW_eq⟩ := takagi3 hzU (toMat_isSymm z)
        have hact_eq : ∀ V : U3, LW_C V.1 z =
            fromMat (OMA.S_mo_510446_c2.coeSym (V * ⟨W, hW⟩)) := fun V => by
          simp only [LW_C, LinearMap.coe_mk, AddHom.coe_mk, hW_eq, OMA.S_mo_510446_c2.coeSym,
            Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        simp_rw [hact_eq]
        have := lintegral_map (hind.comp hf_m) (continuous_mul_const (⟨W, hW⟩ : U3)).measurable (μ := μ)
        rw [hright ⟨W, hW⟩] at this
        exact this.symm
    _ = μ ((fun V => fromMat (OMA.S_mo_510446_c2.coeSym V)) ⁻¹' S) := by
        rw [lintegral_const, measure_univ, mul_one]
        rw [show (fun V => S.indicator (fun _ => (1 : ℝ≥0∞)) (fromMat (OMA.S_mo_510446_c2.coeSym V))) =
            ((fun V => fromMat (OMA.S_mo_510446_c2.coeSym V)) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) by
              ext V; by_cases h : fromMat (OMA.S_mo_510446_c2.coeSym V) ∈ S <;> simp [Set.indicator, h],
          lintegral_indicator (hf_m hS), setLIntegral_one]

private lemma twistedTrace_symVec {x : Fin 6 → ℝ}
    (h0l : 0 ≤ x 0) (h0r : x 0 ≤ 1) (h1l : 0 ≤ x 1) (h1r : x 1 ≤ 1) :
    OMA.S_mo_510446_c2.twistedTrace (OMA.S_mo_510446_c2.trunc (toMat (symVec x))) =
      (1 + x 0) / 2 * (2 * x 1 - 1) ^ 2 -
        4 * Real.sqrt (x 0) * x 1 * (1 - x 1) * Real.cos (x 5) := by
  have htr : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      OMA.S_mo_510446_c2.twistedTrace S =
        (1 / 2 : ℝ) * (‖S 0 0‖ ^ 2 + ‖S 1 1‖ ^ 2 - ‖S 0 1‖ ^ 2 - ‖S 1 0‖ ^ 2) := by
    intro S
    let P : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]
    have hSP : ∀ i j : Fin 2, (S * P) i j = if j = 0 then S i 0 else -S i 1 := by
      intro i j; fin_cases j
      · change (S * P) i 0 = S i 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rw [show P 0 0 = 1 from rfl, show P 1 0 = 0 from rfl]; ring
      · change (S * P) i 1 = -S i 1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rw [show P 0 1 = 0 from rfl, show P 1 1 = -1 from rfl]; ring
    have hP00 : (S * P * S.conjTranspose * P) 0 0 =
        S 0 0 * star (S 0 0) - S 0 1 * star (S 0 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hSP, Matrix.conjTranspose_apply, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      ring
    have hP11 : (S * P * S.conjTranspose * P) 1 1 =
        -(S 1 0 * star (S 1 0)) + S 1 1 * star (S 1 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hSP, Matrix.conjTranspose_apply, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_one, mul_zero, mul_neg, add_zero, zero_add]
      ring
    rw [OMA.S_mo_510446_c2.twistedTrace, show OMA.S_mo_510446_c2.pauliZ = P from rfl,
      Matrix.trace_fin_two, hP00, hP11]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [htr]
  have hn_unit : ∀ (θ : ℝ) (z : ℂ), ‖Complex.exp (Complex.I * (θ : ℂ)) * z‖ = ‖z‖ := by
    intro θ z; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hn_unitn : ∀ (θ : ℝ) (z : ℂ), ‖Complex.exp (-Complex.I * (θ : ℂ)) * z‖ = ‖z‖ := by
    intro θ z
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h00 : ‖(symVec x) 0‖ ^ 2 =
      (1 - x 1) ^ 2 + x 0 * x 1 ^ 2 - 2 * Real.sqrt (x 0) * x 1 * (1 - x 1) * Real.cos (x 5) := by
    simp only [symVec, Matrix.cons_val_zero, mul_assoc, hn_unit, hn_unitn,
      show ‖Complex.exp (Complex.I * (x 2 : ℂ)) ^ 2‖ = 1 by
        rw [norm_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow],
      norm_mul, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      show (Complex.exp (Complex.I * (x 5 : ℂ))).re = Real.cos (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re],
      show (Complex.exp (Complex.I * (x 5 : ℂ))).im = Real.sin (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]]
    nlinarith [Real.cos_sq_add_sin_sq (x 5), Real.sq_sqrt h0l]
  have h11 : ‖(symVec x) 2‖ ^ 2 =
      x 1 ^ 2 + x 0 * (1 - x 1) ^ 2 - 2 * Real.sqrt (x 0) * x 1 * (1 - x 1) * Real.cos (x 5) := by
    simp only [symVec, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_assoc, hn_unit, hn_unitn,
      show ‖Complex.exp (Complex.I * (x 3 : ℂ)) ^ 2‖ = 1 by
        rw [norm_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow],
      norm_mul, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      show (Complex.exp (Complex.I * (x 5 : ℂ))).re = Real.cos (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re],
      show (Complex.exp (Complex.I * (x 5 : ℂ))).im = Real.sin (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]]
    nlinarith [Real.cos_sq_add_sin_sq (x 5), Real.sq_sqrt h0l]
  have h01 : ‖(symVec x) 1‖ ^ 2 =
      x 1 * (1 - x 1) * (1 + x 0 + 2 * Real.sqrt (x 0) * Real.cos (x 5)) := by
    have hs1 : (symVec x) 1 =
        Complex.exp (Complex.I * (x 2 : ℂ)) *
          (Complex.exp (Complex.I * (x 3 : ℂ)) *
            (Complex.exp (-Complex.I * (x 4 : ℂ)) *
              (-(Complex.exp (Complex.I * (x 5 : ℂ)) + (Real.sqrt (x 0) : ℂ)) *
                (Real.sqrt (x 1) : ℂ) * (Real.sqrt (1 - x 1) : ℂ)))) := by
      simp [symVec]; ring
    rw [hs1, hn_unit, hn_unit, hn_unitn]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt h1l, Real.sq_sqrt (by linarith : 0 ≤ 1 - x 1)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      show (Complex.exp (Complex.I * (x 5 : ℂ))).re = Real.cos (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re],
      show (Complex.exp (Complex.I * (x 5 : ℂ))).im = Real.sin (x 5) by
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]]
    have hquad : (Real.cos (x 5) + Real.sqrt (x 0)) * (Real.cos (x 5) + Real.sqrt (x 0)) +
        Real.sin (x 5) * Real.sin (x 5) = 1 + x 0 + 2 * Real.sqrt (x 0) * Real.cos (x 5) := by
      nlinarith [Real.cos_sq_add_sin_sq (x 5), Real.sq_sqrt h0l]
    rw [hquad]; ring
  simp only [OMA.S_mo_510446_c2.trunc, toMat, Matrix.of_apply, Fin.castSucc_zero,
    Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.tail_cons, Matrix.head_cons, h00, h11, h01]
  ring

private noncomputable def Tfun (lam t δ : ℝ) : ℝ :=
  (1 + lam) / 2 * (2 * t - 1) ^ 2 - 4 * Real.sqrt lam * t * (1 - t) * Real.cos δ

private lemma Tfun_gt_neg_one {lam t δ : ℝ} (h0l : 0 < lam) (h0r : lam < 1)
    (h1l : 0 < t) (h1r : t < 1) : -1 < Tfun lam t δ := by
  have hrl : Real.sqrt lam < 1 := by
    calc Real.sqrt lam < Real.sqrt 1 := Real.sqrt_lt_sqrt h0l.le h0r
      _ = 1 := Real.sqrt_one
  have hc : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hnn : 0 ≤ 4 * Real.sqrt lam * t * (1 - t) := by positivity
  have hs : 4 * t * (1 - t) = 1 - (2 * t - 1) ^ 2 := by ring
  have h1 : Tfun lam t δ ≥ (1 + lam) / 2 * (2 * t - 1) ^ 2 - 4 * Real.sqrt lam * t * (1 - t) := by
    simp only [Tfun]; nlinarith
  have h2 : (1 + lam) / 2 * (2 * t - 1) ^ 2 - 4 * Real.sqrt lam * t * (1 - t) =
      (2 * t - 1) ^ 2 * ((1 + Real.sqrt lam) ^ 2 / 2) - Real.sqrt lam := by
    have : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt h0l.le
    nlinarith [hs, this]
  nlinarith [sq_nonneg (2 * t - 1), hrl, Real.sqrt_nonneg lam]

private lemma Tfun_lt_one {lam t δ : ℝ} (h0l : 0 < lam) (h0r : lam < 1)
    (h1l : 0 < t) (h1r : t < 1) : Tfun lam t δ < 1 := by
  have hrl : Real.sqrt lam < 1 := by
    calc Real.sqrt lam < Real.sqrt 1 := Real.sqrt_lt_sqrt h0l.le h0r
      _ = 1 := Real.sqrt_one
  have hc : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
  have hnn : 0 ≤ 4 * Real.sqrt lam * t * (1 - t) := by positivity
  have hs : 4 * t * (1 - t) = 1 - (2 * t - 1) ^ 2 := by ring
  have h1 : Tfun lam t δ ≤ (1 + lam) / 2 * (2 * t - 1) ^ 2 + 4 * Real.sqrt lam * t * (1 - t) := by
    simp only [Tfun]; nlinarith
  have hsq : (2 * t - 1) ^ 2 < 1 := by nlinarith
  have h2 : (1 + lam) / 2 * (2 * t - 1) ^ 2 + Real.sqrt lam * (1 - (2 * t - 1) ^ 2) < 1 := by
    nlinarith [sq_nonneg (2 * t - 1), h0r, hrl, hsq]
  nlinarith [hs]

private lemma volume_t_slice_Tfun {lam δ τ : ℝ} (h0l : 0 < lam) (h0r : lam < 1) :
    let c := Real.sqrt lam * Real.cos δ
    let b := Real.sqrt lam * Real.sin δ
    volume {t ∈ Ioo (0 : ℝ) 1 | Tfun lam t δ ≤ τ} =
      ENNReal.ofReal (min 1 (Real.sqrt (max 0 (2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2))))) := by
  intro c b
  have hden_eq : (1 + c) ^ 2 + b ^ 2 = 1 + lam + 2 * c := by
    simp only [c, b]
    have hcs := Real.cos_sq_add_sin_sq δ
    have hsq := Real.sq_sqrt h0l.le
    nlinarith
  have hrl : Real.sqrt lam < 1 := by
    calc Real.sqrt lam < Real.sqrt 1 := Real.sqrt_lt_sqrt h0l.le h0r
      _ = 1 := Real.sqrt_one
  have hc_gt : -1 < c := by nlinarith [Real.neg_one_le_cos δ, Real.sqrt_nonneg lam, hrl]
  have hden_pos : 0 < (1 + c) ^ 2 + b ^ 2 := by nlinarith
  set M := min 1 (Real.sqrt (max 0 (2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2))))
  have hM_nn : 0 ≤ M := le_min zero_le_one (Real.sqrt_nonneg _)
  have hM_le : M ≤ 1 := min_le_left _ _
  have hT_eq : ∀ t : ℝ, Tfun lam t δ =
      (2 * t - 1) ^ 2 * (((1 + c) ^ 2 + b ^ 2) / 2) - c := fun t => by
    rw [hden_eq]; simp only [Tfun, c]; ring
  by_cases hτc : τ + c < 0
  · have hemp : {t ∈ Ioo (0 : ℝ) 1 | Tfun lam t δ ≤ τ} = ∅ := by
      ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro _; rw [hT_eq]; nlinarith [sq_nonneg (2 * t - 1)]
    have hneg : 2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
    rw [hemp, measure_empty, show M = 0 by simp [M, max_eq_left hneg], ENNReal.ofReal_zero]
  push_neg at hτc
  have hdiv_nn : 0 ≤ 2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2) :=
    div_nonneg (by linarith) hden_pos.le
  have hiff : ∀ t : ℝ, Tfun lam t δ ≤ τ ↔ |2 * t - 1| ≤ Real.sqrt (max 0 (2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2))) := by
    intro t; rw [hT_eq, max_eq_right hdiv_nn]
    constructor
    · intro h
      have hsq : (2 * t - 1) ^ 2 ≤ 2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2) := by
        rw [le_div_iff₀ hden_pos]; linarith
      calc |2 * t - 1| = Real.sqrt ((2 * t - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2)) := Real.sqrt_le_sqrt hsq
    · intro h
      have hsq : (2 * t - 1) ^ 2 ≤ 2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2) := by
        calc (2 * t - 1) ^ 2 = |2 * t - 1| ^ 2 := (sq_abs _).symm
          _ ≤ Real.sqrt (2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = 2 * (τ + c) / ((1 + c) ^ 2 + b ^ 2) := Real.sq_sqrt hdiv_nn
      have := (le_div_iff₀ hden_pos).mp hsq; linarith
  have hset : {t ∈ Ioo (0 : ℝ) 1 | Tfun lam t δ ≤ τ} =
      Ioo (0 : ℝ) 1 ∩ Icc ((1 - M) / 2) ((1 + M) / 2) := by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_setOf_eq, hiff]
    constructor
    · intro ⟨⟨ht0, ht1⟩, hab⟩
      have h1 : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |2 * t - 1| ≤ M := le_min h1 hab
      obtain ⟨hl, hr⟩ := abs_le.mp h2
      exact ⟨⟨ht0, ht1⟩, by linarith, by linarith⟩
    · intro ⟨⟨ht0, ht1⟩, hl, hr⟩
      have h1 : |2 * t - 1| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨ht0, ht1⟩, le_trans h1 (min_le_right _ _)⟩
  rw [hset]
  by_cases hM0 : M = 0
  · rw [hM0, ENNReal.ofReal_zero]
    have : Ioo (0 : ℝ) 1 ∩ Icc ((1 - 0) / 2) ((1 + 0) / 2) = {1 / 2} := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_singleton_iff]
      constructor
      · intro ⟨_, h1, h2⟩; linarith
      · rintro rfl; norm_num
    rw [this, measure_singleton]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hae : (Ioo (0 : ℝ) 1 ∩ Icc ((1 - M) / 2) ((1 + M) / 2) : Set ℝ) =ᵐ[volume]
        Ioo ((1 - M) / 2) ((1 + M) / 2) := by
      have hlo : 0 ≤ (1 - M) / 2 := by linarith
      have hhi : (1 + M) / 2 ≤ 1 := by linarith
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun t ⟨⟨_, hl, hr⟩, hn⟩ => ?_)
          (measure_union_null (measure_singleton ((1 - M) / 2)) (measure_singleton ((1 + M) / 2)))
        by_contra h
        simp only [mem_union, mem_singleton_iff, not_or] at h
        exact hn ⟨lt_of_le_of_ne hl (Ne.symm h.1), lt_of_le_of_ne hr h.2⟩
      · have : Ioo ((1 - M) / 2) ((1 + M) / 2) \ (Ioo 0 1 ∩ Icc ((1 - M) / 2) ((1 + M) / 2)) = ∅ := by
          ext t; constructor
          · rintro ⟨⟨hl, hr⟩, hn⟩; exact hn ⟨⟨by linarith, by linarith⟩, hl.le, hr.le⟩
          · intro h; exact h.elim
        rw [this, measure_empty]
    rw [measure_congr hae, Real.volume_Ioo]
    congr 1; ring

private lemma volume_Ω_lam_Iic (τ : ℝ) :
    (ENNReal.ofReal ((2 * Real.pi) ^ 4))⁻¹ * volume {x ∈ Ω | x 0 ≤ τ} =
      ∫⁻ x in Iic τ, ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0) := by
  have hvol : volume {x ∈ Ω | x 0 ≤ τ} =
      volume (Ioo 0 1 ∩ Iic τ) * ENNReal.ofReal ((2 * Real.pi) ^ 4) := by
    have heq : {x ∈ Ω | x 0 ≤ τ} = Set.univ.pi (fun i : Fin 6 =>
        match i with
        | 0 => Ioo 0 1 ∩ Iic τ | 1 => Ioo 0 1
        | 2 => Ioo (-Real.pi) Real.pi | 3 => Ioo (-Real.pi) Real.pi
        | 4 => Ioo (-Real.pi) Real.pi | 5 => Ioo (-Real.pi) Real.pi) := by
      ext x; simp only [Ω, mem_setOf_eq, mem_univ_pi]
      constructor
      · rintro ⟨⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, h5l, h5r⟩, hτ⟩ i
        fin_cases i
        · exact ⟨⟨h0l, h0r⟩, hτ⟩
        all_goals exact ⟨by assumption, by assumption⟩
      · intro h
        exact ⟨⟨(h 0).1.1, (h 0).1.2, (h 1).1, (h 1).2, (h 2).1, (h 2).2,
          (h 3).1, (h 3).2, (h 4).1, (h 4).2, (h 5).1, (h 5).2⟩, (h 0).2⟩
    rw [heq, volume_pi_pi, Fin.prod_univ_six]
    simp only [Real.volume_Ioo]
    have hp : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [sub_zero, hp, ENNReal.ofReal_one, mul_one]
    rw [mul_assoc (volume _), mul_assoc (volume _), mul_assoc (volume _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * (2 * Real.pi)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * (2 * Real.pi) * (2 * Real.pi))]
    congr 2; ring
  rw [hvol, mul_comm (volume _), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul]
  rw [← lintegral_indicator measurableSet_Iic,
    show (Iic τ).indicator (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0)) =
      (Ioo 0 1 ∩ Iic τ).indicator (fun _ => (1 : ℝ≥0∞)) by
        ext x; by_cases hx : x ∈ Iic τ <;> by_cases h01 : 0 < x ∧ x < 1 <;>
          simp [Set.indicator, hx, h01],
    lintegral_indicator (measurableSet_Ioo.inter measurableSet_Iic), setLIntegral_one]

private def diskD : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < 1}
private def polarP : Set (Fin 2 → ℝ) := {q | -Real.pi / 2 < q 0 ∧ q 0 < Real.pi / 2 ∧ 0 < q 1 ∧ q 1 < 2 * Real.cos (q 0)}
private def polarQ1 : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi}
private noncomputable def psi1 (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (p 0) * Real.cos (p 1), Real.sqrt (p 0) * Real.sin (p 1)]
private noncomputable def psi2 (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-1 + q 1 * Real.cos (q 0), q 1 * Real.sin (q 0)]
private noncomputable def gDisk (τ' : ℝ) (y : Fin 2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (Real.sqrt (max 0 (2 * (τ' + y 0) / ((1 + y 0) ^ 2 + y 1 ^ 2)))))

private lemma measurableSet_diskD : MeasurableSet diskD :=
  (isOpen_lt ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)) continuous_const).measurableSet

private lemma measurableSet_polarP : MeasurableSet polarP := by
  have h0 : Continuous (fun q : Fin 2 → ℝ => q 0) := continuous_apply (0 : Fin 2)
  have h1 : Continuous (fun q : Fin 2 → ℝ => q 1) := continuous_apply (1 : Fin 2)
  exact ((isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 (continuous_const.mul (Real.continuous_cos.comp h0)))))).measurableSet

private lemma measurableSet_polarQ1 : MeasurableSet polarQ1 := by
  have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply (0 : Fin 2)
  have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply (1 : Fin 2)
  exact ((isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))).measurableSet

private lemma T_LHS_to_Q1 (τ' : ℝ) :
    (ENNReal.ofReal ((2 * Real.pi) ^ 4))⁻¹ * volume {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ'} =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ p in polarQ1, ENNReal.ofReal (1 / 2) * gDisk τ' (psi1 p) := by
  let Q1 := polarQ1; let Ψ1 := psi1; let gD := gDisk τ'
  have hQ1_m : MeasurableSet Q1 := measurableSet_polarQ1
  have hsplit_all : volume {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ'} =
      ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ p in Q1, gD (Ψ1 p) := by
    have hdrop : ∀ (n : ℕ) (k : Fin (n + 1)) (a b : ℝ)
        (Tset : Set (Fin n → ℝ)) (hTm : MeasurableSet Tset),
        volume {x : Fin (n + 1) → ℝ | a < x k ∧ x k < b ∧ Fin.removeNth k x ∈ Tset} =
          ENNReal.ofReal (b - a) * volume Tset := by
      intro n k a b Tset hTm
      let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
      have hmpk := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
      let S : Set (Fin (n + 1) → ℝ) := {x | a < x k ∧ x k < b ∧ Fin.removeNth k x ∈ Tset}
      have hpre : ek.symm ⁻¹' S = Ioo a b ×ˢ Tset := by
        ext ⟨t, y⟩; simp only [S, mem_preimage, mem_setOf_eq, mem_prod, mem_Ioo,
          ek, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.removeNth_insertNth, Fin.insertNth_apply_same, and_assoc]
      have hSm : MeasurableSet S :=
        (isOpen_lt continuous_const (continuous_apply k)).measurableSet.inter
          ((isOpen_lt (continuous_apply k) continuous_const).measurableSet.inter
            (hTm.preimage (measurable_pi_lambda (Fin.removeNth k) fun j => measurable_pi_apply (k.succAbove j))))
      have hvol : volume S = volume (ek.symm ⁻¹' S) :=
        (hmpk.symm.measure_preimage hSm.nullMeasurableSet).symm
      rw [show {x : Fin (n + 1) → ℝ | a < x k ∧ x k < b ∧ Fin.removeNth k x ∈ Tset} = S from rfl,
        hvol, hpre, show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        Measure.prod_prod, Real.volume_Ioo]
    let S3 : Set (Fin 3 → ℝ) := {u | 0 < u 0 ∧ u 0 < 1 ∧ 0 < u 1 ∧ u 1 < 1 ∧
      -Real.pi < u 2 ∧ u 2 < Real.pi ∧ Tfun (u 0) (u 1) (u 2) ≤ τ'}
    have hS3m : MeasurableSet S3 := by
      have h0 : Continuous fun u : Fin 3 → ℝ => u 0 := continuous_apply 0
      have h1 : Continuous fun u : Fin 3 → ℝ => u 1 := continuous_apply 1
      have h2 : Continuous fun u : Fin 3 → ℝ => u 2 := continuous_apply 2
      exact (measurableSet_lt measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h1.measurable).inter
        ((measurableSet_lt h1.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h2.measurable).inter
        ((measurableSet_lt h2.measurable measurable_const).inter
        (isClosed_le (show Continuous fun u : Fin 3 → ℝ => Tfun (u 0) (u 1) (u 2) by unfold Tfun; fun_prop) continuous_const).measurableSet)))))
    let S4 : Set (Fin 4 → ℝ) := {u | 0 < u 0 ∧ u 0 < 1 ∧ 0 < u 1 ∧ u 1 < 1 ∧
      -Real.pi < u 2 ∧ u 2 < Real.pi ∧ -Real.pi < u 3 ∧ u 3 < Real.pi ∧ Tfun (u 0) (u 1) (u 3) ≤ τ'}
    have hS4m : MeasurableSet S4 := by
      have h0 : Continuous fun u : Fin 4 → ℝ => u 0 := continuous_apply 0
      have h1 : Continuous fun u : Fin 4 → ℝ => u 1 := continuous_apply 1
      have h2 : Continuous fun u : Fin 4 → ℝ => u 2 := continuous_apply 2
      have h3 : Continuous fun u : Fin 4 → ℝ => u 3 := continuous_apply 3
      exact (measurableSet_lt measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h1.measurable).inter
        ((measurableSet_lt h1.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h2.measurable).inter
        ((measurableSet_lt h2.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h3.measurable).inter
        ((measurableSet_lt h3.measurable measurable_const).inter
        (isClosed_le (show Continuous fun u : Fin 4 → ℝ => Tfun (u 0) (u 1) (u 3) by unfold Tfun; fun_prop) continuous_const).measurableSet)))))))
    let S5 : Set (Fin 5 → ℝ) := {u | 0 < u 0 ∧ u 0 < 1 ∧ 0 < u 1 ∧ u 1 < 1 ∧
      -Real.pi < u 2 ∧ u 2 < Real.pi ∧ -Real.pi < u 3 ∧ u 3 < Real.pi ∧
      -Real.pi < u 4 ∧ u 4 < Real.pi ∧ Tfun (u 0) (u 1) (u 4) ≤ τ'}
    have hS5m : MeasurableSet S5 := by
      have h0 : Continuous fun u : Fin 5 → ℝ => u 0 := continuous_apply 0
      have h1 : Continuous fun u : Fin 5 → ℝ => u 1 := continuous_apply 1
      have h2 : Continuous fun u : Fin 5 → ℝ => u 2 := continuous_apply 2
      have h3 : Continuous fun u : Fin 5 → ℝ => u 3 := continuous_apply 3
      have h4 : Continuous fun u : Fin 5 → ℝ => u 4 := continuous_apply 4
      exact (measurableSet_lt measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h1.measurable).inter
        ((measurableSet_lt h1.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h2.measurable).inter
        ((measurableSet_lt h2.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h3.measurable).inter
        ((measurableSet_lt h3.measurable measurable_const).inter
        ((measurableSet_lt measurable_const h4.measurable).inter
        ((measurableSet_lt h4.measurable measurable_const).inter
        (isClosed_le (show Continuous fun u : Fin 5 → ℝ => Tfun (u 0) (u 1) (u 4) by unfold Tfun; fun_prop) continuous_const).measurableSet)))))))))
    have h65 : volume {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ'} =
        ENNReal.ofReal (2 * Real.pi) * volume S5 := by
      have heq : {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ'} =
          {x : Fin 6 → ℝ | -Real.pi < x 2 ∧ x 2 < Real.pi ∧ Fin.removeNth 2 x ∈ S5} := by
        ext x
        have h0 : Fin.removeNth (2 : Fin 6) x 0 = x 0 := rfl
        have h1 : Fin.removeNth (2 : Fin 6) x 1 = x 1 := rfl
        have h2 : Fin.removeNth (2 : Fin 6) x 2 = x 3 := rfl
        have h3 : Fin.removeNth (2 : Fin 6) x 3 = x 4 := rfl
        have h4 : Fin.removeNth (2 : Fin 6) x 4 = x 5 := rfl
        simp only [Ω, S5, mem_setOf_eq, h0, h1, h2, h3, h4]; tauto
      rw [heq, hdrop 5 2 (-Real.pi) Real.pi S5 hS5m]; congr 2; ring
    have h54 : volume S5 = ENNReal.ofReal (2 * Real.pi) * volume S4 := by
      have heq : S5 = {x : Fin 5 → ℝ | -Real.pi < x 2 ∧ x 2 < Real.pi ∧ Fin.removeNth 2 x ∈ S4} := by
        ext x
        have h0 : Fin.removeNth (2 : Fin 5) x 0 = x 0 := rfl
        have h1 : Fin.removeNth (2 : Fin 5) x 1 = x 1 := rfl
        have h2 : Fin.removeNth (2 : Fin 5) x 2 = x 3 := rfl
        have h3 : Fin.removeNth (2 : Fin 5) x 3 = x 4 := rfl
        simp only [S5, S4, mem_setOf_eq, h0, h1, h2, h3]; tauto
      rw [heq, hdrop 4 2 (-Real.pi) Real.pi S4 hS4m]; congr 2; ring
    have h43 : volume S4 = ENNReal.ofReal (2 * Real.pi) * volume S3 := by
      have heq : S4 = {x : Fin 4 → ℝ | -Real.pi < x 2 ∧ x 2 < Real.pi ∧ Fin.removeNth 2 x ∈ S3} := by
        ext x
        have h0 : Fin.removeNth (2 : Fin 4) x 0 = x 0 := rfl
        have h1 : Fin.removeNth (2 : Fin 4) x 1 = x 1 := rfl
        have h2 : Fin.removeNth (2 : Fin 4) x 2 = x 3 := rfl
        simp only [S4, S3, mem_setOf_eq, h0, h1, h2]; tauto
      rw [heq, hdrop 3 2 (-Real.pi) Real.pi S3 hS3m]; congr 2; ring
    have h32 : volume S3 = ∫⁻ p in Q1, gD (Ψ1 p) := by
      let e3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
      have hmp3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
      have hvol := (hmp3.symm.measure_preimage hS3m.nullMeasurableSet).symm
      rw [hvol, show (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume from rfl,
        Measure.prod_apply_symm (e3.symm.measurable hS3m)]
      rw [← lintegral_indicator hQ1_m]
      congr 1; ext p
      have h0 : ∀ t : ℝ, Fin.insertNth (α := fun _ => ℝ) (1 : Fin 3) t p 0 = p 0 := fun t => by
        simpa using Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 3) t p 0
      have h1 : ∀ t : ℝ, Fin.insertNth (α := fun _ => ℝ) (1 : Fin 3) t p 1 = t := fun t =>
        Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 3) t p
      have h2 : ∀ t : ℝ, Fin.insertNth (α := fun _ => ℝ) (1 : Fin 3) t p 2 = p 1 := fun t => by
        simpa using Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 3) t p 1
      by_cases hp : p ∈ Q1
      · rw [Set.indicator_of_mem hp]
        have hset : (fun x : ℝ => (x, p)) ⁻¹' (e3.symm ⁻¹' S3) =
            {t ∈ Ioo (0 : ℝ) 1 | Tfun (p 0) t (p 1) ≤ τ'} := by
          ext t; simp only [mem_preimage, mem_setOf_eq, mem_Ioo, S3, e3,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, h0, h1, h2]
          exact ⟨fun ⟨_, _, ht0, ht1, _, _, hT⟩ => ⟨⟨ht0, ht1⟩, hT⟩,
            fun ⟨⟨ht0, ht1⟩, hT⟩ => ⟨hp.1, hp.2.1, ht0, ht1, hp.2.2.1, hp.2.2.2, hT⟩⟩
        rw [hset]
        have hvt := volume_t_slice_Tfun (τ := τ') (δ := p 1) hp.1 hp.2.1
        rw [hvt]
        simp only [gD, gDisk, Ψ1, psi1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          ENNReal.ofReal_min, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hp]
        have hemp : (fun x : ℝ => (x, p)) ⁻¹' (e3.symm ⁻¹' S3) = ∅ := by
          ext t; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, S3, e3,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, h0, h1, h2]
          rintro ⟨h0l, h0r, _, _, h2l, h2r, _⟩
          exact hp ⟨h0l, h0r, h2l, h2r⟩
        rw [hemp, measure_empty]
    rw [h65, h54, h43, h32, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [hsplit_all]
  rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero]

private lemma T_Q1_to_D (τ' : ℝ) :
    ∫⁻ p in polarQ1, ENNReal.ofReal (1 / 2) * gDisk τ' (psi1 p) = ∫⁻ y in diskD, gDisk τ' y := by
  let D := diskD; let Q1 := polarQ1; let Ψ1 := psi1; let gD := gDisk τ'
  have hD_m : MeasurableSet D := measurableSet_diskD
  have hQ1_m : MeasurableSet Q1 := measurableSet_polarQ1
  have hfd1 : ∀ p ∈ Q1, HasFDerivWithinAt Ψ1 (fderiv ℝ Ψ1 p) Q1 p ∧ |(fderiv ℝ Ψ1 p).det| = 1 / 2 := by
    intro p hp
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v =>
          ![Real.cos (p 1) / (2 * Real.sqrt (p 0)) * v 0 - Real.sqrt (p 0) * Real.sin (p 1) * v 1,
            Real.sin (p 1) / (2 * Real.sqrt (p 0)) * v 0 + Real.sqrt (p 0) * Real.cos (p 1) * v 1]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
    have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
    have hsq := (Real.hasDerivAt_sqrt hp.1.ne').comp_hasFDerivAt p h0
    have hco := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1
    have hsi := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p h1
    have hfd : HasFDerivAt Ψ1 L.toContinuousLinearMap p := by
      have hpi : HasFDerivAt Ψ1 (ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp L.toContinuousLinearMap) p := by
        refine hasFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        · refine (hsq.mul hco).congr_fderiv ?_; ext v; simp [L, smul_eq_mul]; ring
        · refine (hsq.mul hsi).congr_fderiv ?_; ext v; simp [L, smul_eq_mul]; ring
      exact hpi.congr_fderiv (by ext v i; rfl)
    refine ⟨by rw [hfd.fderiv]; exact hfd.hasFDerivWithinAt, ?_⟩
    rw [hfd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    have hmat : LinearMap.toMatrix' L = Matrix.of
        ![![Real.cos (p 1) / (2 * Real.sqrt (p 0)), -Real.sqrt (p 0) * Real.sin (p 1)],
          ![Real.sin (p 1) / (2 * Real.sqrt (p 0)), Real.sqrt (p 0) * Real.cos (p 1)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix'_apply]
    rw [show L.toContinuousLinearMap.toLinearMap = L from rfl, hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hne : Real.sqrt (p 0) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
    have hdet_eq : Real.cos (p 1) / (2 * Real.sqrt (p 0)) * (Real.sqrt (p 0) * Real.cos (p 1)) -
        (-Real.sqrt (p 0) * Real.sin (p 1)) * (Real.sin (p 1) / (2 * Real.sqrt (p 0))) = 1 / 2 := by
      field_simp [hne]; nlinarith [Real.cos_sq_add_sin_sq (p 1)]
    rw [hdet_eq]; norm_num
  have hinj1 : InjOn Ψ1 Q1 := by
    intro p hp q hq hpq
    have h0 := congrFun hpq 0; have h1 := congrFun hpq 1
    simp only [Ψ1, psi1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    have hrad : p 0 = q 0 := by
      have h0s := congrArg (fun a : ℝ => a ^ 2) h0
      have h1s := congrArg (fun a : ℝ => a ^ 2) h1
      have hp_eq : (Real.sqrt (p 0) * Real.cos (p 1)) ^ 2 + (Real.sqrt (p 0) * Real.sin (p 1)) ^ 2 = p 0 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp.1.le, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have hq_eq : (Real.sqrt (q 0) * Real.cos (q 1)) ^ 2 + (Real.sqrt (q 0) * Real.sin (q 1)) ^ 2 = q 0 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq.1.le, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      linarith only [h0s, h1s, hp_eq, hq_eq]
    have hcexp : ((Real.sqrt (p 0) : ℂ) * Complex.exp (Complex.I * (p 1 : ℂ))) =
        ((Real.sqrt (q 0) : ℂ) * Complex.exp (Complex.I * (q 1 : ℂ))) := by
      apply Complex.ext <;> simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, h0, h1]
    have hang : p 1 = q 1 := by
      have hp_a := (norm_mul_cexp_slit (Real.sqrt_pos.mpr hp.1) hp.2.2.1 hp.2.2.2).2
      have hq_a := (norm_mul_cexp_slit (Real.sqrt_pos.mpr hq.1) hq.2.2.1 hq.2.2.2).2
      exact hp_a.symm.trans ((congrArg Complex.arg hcexp).trans hq_a)
    ext i; fin_cases i <;> assumption
  have hchg1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ1_m
    (fun p hp => (hfd1 p hp).1) hinj1 gD
  have hchg1' : ∫⁻ y in Ψ1 '' Q1, gD y = ∫⁻ p in Q1, ENNReal.ofReal (1 / 2) * gD (Ψ1 p) := by
    refine hchg1.trans (setLIntegral_congr_fun hQ1_m fun p hp => ?_)
    rw [(hfd1 p hp).2]
  rw [← hchg1']
  refine setLIntegral_congr ?_
  have hsub : Ψ1 '' Q1 ⊆ D := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [D, diskD, mem_setOf_eq, Ψ1, psi1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hnorm : (Real.sqrt (p 0) * Real.cos (p 1)) ^ 2 + (Real.sqrt (p 0) * Real.sin (p 1)) ^ 2 = p 0 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hp.1.le, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    linarith only [hnorm, hp.2.1]
  refine ae_eq_set.mpr ⟨by rw [diff_eq_empty.mpr hsub, measure_empty], ?_⟩
  refine measure_mono_null (fun y ⟨hyD, hynot⟩ => ?_)
    (show volume {y : Fin 2 → ℝ | y 1 = 0} = 0 by
      let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
      let S0 : Set (Fin 2 → ℝ) := {y | y 1 = 0}
      have hS0m : MeasurableSet S0 := (isClosed_eq (continuous_apply 1) continuous_const).measurableSet
      have hvol0 : volume S0 = (volume.prod volume) (e2.symm ⁻¹' S0) :=
        (hmp.symm.measure_preimage hS0m.nullMeasurableSet).symm
      have hpre0 : e2.symm ⁻¹' S0 = ({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin 1 → ℝ)) := by
        ext ⟨t, y⟩
        simp [S0, e2, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_apply_same]
      rw [show {y : Fin 2 → ℝ | y 1 = 0} = S0 from rfl, hvol0, hpre0,
        Measure.prod_prod, Real.volume_singleton, zero_mul])
  by_contra hy1
  apply hynot
  let w : ℂ := ⟨y 0, y 1⟩
  have hw_ne : w ≠ 0 := fun h => hy1 (by simpa [w] using congrArg Complex.im h)
  have hlam_p : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hlam_lt : ‖w‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change y 0 ^ 2 + y 1 ^ 2 < 1 at hyD
    simpa [w, sq] using hyD
  have hθ_lt : Complex.arg w < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) fun h =>
    hy1 (Complex.arg_eq_pi_iff.mp h).2
  have hmemQ : ![‖w‖ ^ 2, Complex.arg w] ∈ Q1 := by
    dsimp only [Q1, mem_setOf_eq]
    exact ⟨hlam_p, hlam_lt, Complex.neg_pi_lt_arg w, hθ_lt⟩
  refine ⟨![‖w‖ ^ 2, Complex.arg w], hmemQ, ?_⟩
  ext i; fin_cases i
  · simp [Ψ1, psi1, Real.sqrt_sq (norm_nonneg w), w, Complex.cos_arg hw_ne,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
  · simp [Ψ1, psi1, Real.sqrt_sq (norm_nonneg w), w, Complex.sin_arg,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]

private lemma T_D_to_P (τ' : ℝ) :
    ∫⁻ y in diskD, gDisk τ' y = ∫⁻ q in polarP, ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1)) := by
  let D := diskD; let P := polarP; let Ψ2 := psi2; let gD := gDisk τ'
  have hD_m : MeasurableSet D := measurableSet_diskD
  have hP_m : MeasurableSet P := measurableSet_polarP
  have hfd2 : ∀ q ∈ P, HasFDerivWithinAt Ψ2 (fderiv ℝ Ψ2 q) P q ∧ |(fderiv ℝ Ψ2 q).det| = q 1 := by
    intro q hq
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v =>
          ![-(q 1 * Real.sin (q 0)) * v 0 + Real.cos (q 0) * v 1,
            q 1 * Real.cos (q 0) * v 0 + Real.sin (q 0) * v 1]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
    have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
    have hco := (Real.hasDerivAt_cos (q 0)).comp_hasFDerivAt q h0
    have hsi := (Real.hasDerivAt_sin (q 0)).comp_hasFDerivAt q h0
    have hfd : HasFDerivAt Ψ2 L.toContinuousLinearMap q := by
      have hpi : HasFDerivAt Ψ2 (ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp L.toContinuousLinearMap) q := by
        refine hasFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        · refine ((hasFDerivAt_const (-1 : ℝ) q).add (h1.mul hco)).congr_fderiv ?_
          ext v; simp [L, smul_eq_mul]; ring
        · refine (h1.mul hsi).congr_fderiv ?_; ext v; simp [L, smul_eq_mul]; ring
      exact hpi.congr_fderiv (by ext v i; rfl)
    refine ⟨by rw [hfd.fderiv]; exact hfd.hasFDerivWithinAt, ?_⟩
    rw [hfd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    have hmat : LinearMap.toMatrix' L = Matrix.of
        ![![-(q 1 * Real.sin (q 0)), Real.cos (q 0)],
          ![q 1 * Real.cos (q 0), Real.sin (q 0)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix'_apply]
    rw [show L.toContinuousLinearMap.toLinearMap = L from rfl, hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hdet_eq : -(q 1 * Real.sin (q 0)) * Real.sin (q 0) -
        Real.cos (q 0) * (q 1 * Real.cos (q 0)) = -q 1 := by
      linear_combination -q 1 * Real.sin_sq_add_cos_sq (q 0)
    rw [hdet_eq, abs_neg, abs_of_pos hq.2.2.1]
  have hinj2 : InjOn Ψ2 P := by
    intro p hp q hq hpq
    have h0 := congrFun hpq 0; have h1 := congrFun hpq 1
    simp only [Ψ2, psi2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    have h0' : p 1 * Real.cos (p 0) = q 1 * Real.cos (q 0) := by linarith
    change -Real.pi / 2 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1 ∧ p 1 < 2 * Real.cos (p 0) at hp
    change -Real.pi / 2 < q 0 ∧ q 0 < Real.pi / 2 ∧ 0 < q 1 ∧ q 1 < 2 * Real.cos (q 0) at hq
    have hrad : p 1 = q 1 := by
      have h0s := congrArg (fun a : ℝ => a ^ 2) h0'
      have h1s := congrArg (fun a : ℝ => a ^ 2) h1
      have hsq_eq : p 1 ^ 2 = q 1 ^ 2 := by
        linear_combination h0s + h1s - p 1 ^ 2 * Real.cos_sq_add_sin_sq (p 0) + q 1 ^ 2 * Real.cos_sq_add_sin_sq (q 0)
      have hsum_pos : 0 < p 1 + q 1 := add_pos hp.2.2.1 hq.2.2.1
      have hfac : (p 1 - q 1) * (p 1 + q 1) = 0 := by linear_combination hsq_eq
      linarith only [(mul_eq_zero.mp hfac).resolve_right hsum_pos.ne']
    have hcexp : ((p 1 : ℂ) * Complex.exp (Complex.I * (p 0 : ℂ))) =
        ((q 1 : ℂ) * Complex.exp (Complex.I * (q 0 : ℂ))) := by
      apply Complex.ext <;> simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, h0', h1]
    have hang : p 0 = q 0 := by
      have hp_a := (norm_mul_cexp_slit (r := p 1) (θ := p 0) hp.2.2.1 (by linarith [hp.1, Real.pi_pos]) (by linarith [hp.2.1, Real.pi_pos])).2
      have hq_a := (norm_mul_cexp_slit (r := q 1) (θ := q 0) hq.2.2.1 (by linarith [hq.1, Real.pi_pos]) (by linarith [hq.2.1, Real.pi_pos])).2
      exact hp_a.symm.trans ((congrArg Complex.arg hcexp).trans hq_a)
    ext i; fin_cases i <;> assumption
  have himg : Ψ2 '' P = D := by
    ext y; constructor
    · rintro ⟨q, hq, rfl⟩
      change -Real.pi / 2 < q 0 ∧ q 0 < Real.pi / 2 ∧ 0 < q 1 ∧ q 1 < 2 * Real.cos (q 0) at hq
      simp only [D, diskD, mem_setOf_eq, Ψ2, psi2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hcs := Real.sin_sq_add_cos_sq (q 0)
      have hsq : (-1 + q 1 * Real.cos (q 0)) ^ 2 + (q 1 * Real.sin (q 0)) ^ 2 =
          1 + q 1 * (q 1 - 2 * Real.cos (q 0)) := by linear_combination q 1 ^ 2 * hcs
      have hprod_neg : q 1 * (q 1 - 2 * Real.cos (q 0)) < 0 := mul_neg_of_pos_of_neg hq.2.2.1 (by linarith only [hq.2.2.2])
      linarith only [hsq, hprod_neg]
    · intro hy
      change y 0 ^ 2 + y 1 ^ 2 < 1 at hy
      let w : ℂ := ⟨y 0 + 1, y 1⟩
      have hw_re : 0 < w.re := by
        change 0 < y 0 + 1
        have hsq0 : y 0 ^ 2 < 1 := by linarith only [hy, sq_nonneg (y 1)]
        nlinarith only [hsq0]
      have hw_ne : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith only [this, hw_re]
      have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hθ1 : -Real.pi / 2 < Complex.arg w := by
        by_contra hle; push_neg at hle
        have hcn : Real.cos (Complex.arg w) ≤ 0 := by
          have := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi / 2 ≤ -Complex.arg w)
            (by linarith [Complex.neg_pi_lt_arg w])
          simpa [Real.cos_neg] using this
        rw [Complex.cos_arg hw_ne] at hcn
        linarith [div_pos hw_re hr_pos]
      have hθ2 : Complex.arg w < Real.pi / 2 := by
        by_contra hge; push_neg at hge
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Complex.arg_le_pi w])
        rw [Complex.cos_arg hw_ne] at this
        linarith [div_pos hw_re hr_pos]
      have hρ_lt : ‖w‖ < 2 * Real.cos (Complex.arg w) := by
        rw [Complex.cos_arg hw_ne]
        rw [show 2 * (w.re / ‖w‖) = 2 * w.re / ‖w‖ by ring, lt_div_iff₀ hr_pos]
        have hns : ‖w‖ ^ 2 = (y 0 + 1) ^ 2 + y 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, sq]
        rw [← sq]
        change ‖w‖ ^ 2 < 2 * (y 0 + 1)
        linarith [hns, hy]
      refine ⟨![Complex.arg w, ‖w‖], ⟨hθ1, hθ2, hr_pos, hρ_lt⟩, ?_⟩
      ext i; match i with
      | 0 =>
        simp only [Ψ2, psi2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Complex.cos_arg hw_ne]
        have : ‖w‖ * (w.re / ‖w‖) = w.re := mul_div_cancel₀ _ hr_pos.ne'
        rw [this]; dsimp only [w]; ring
      | 1 =>
        simp only [Ψ2, psi2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Complex.sin_arg]
        have : ‖w‖ * (w.im / ‖w‖) = w.im := mul_div_cancel₀ _ hr_pos.ne'
        rw [this]
  change ∫⁻ y in D, gD y = ∫⁻ q in P, ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1))
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP_m
    (fun q hq => (hfd2 q hq).1) hinj2 gD]
  refine setLIntegral_congr_fun hP_m (fun q hq => ?_)
  dsimp only [gD, gDisk]
  rw [(hfd2 q hq).2, ← ENNReal.ofReal_mul hq.2.2.1.le]
  congr 1
  have hden : (1 + (-1 + q 1 * Real.cos (q 0))) ^ 2 + (q 1 * Real.sin (q 0)) ^ 2 = q 1 ^ 2 := by
    linear_combination q 1 ^ 2 * Real.sin_sq_add_cos_sq (q 0)
  simp only [Ψ2, psi2, sMax, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hden]
  congr 2; ring

private lemma T_P_sym (τ' : ℝ) :
    ∫⁻ q in polarP, ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1)) =
      2 * ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ ρ in Ioo 0 (2 * Real.cos θ),
        ENNReal.ofReal (ρ * sMax τ' θ ρ) := by
  let P := polarP
  have hP_m : MeasurableSet P := measurableSet_polarP
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp2 := volume_preserving_finTwoArrow ℝ
  have hsMax_m : Measurable (fun q : Fin 2 → ℝ => sMax τ' (q 0) (q 1)) := by
    unfold sMax
    have hnum : Measurable (fun q : Fin 2 → ℝ => 2 * (τ' - (1 - q 1 * Real.cos (q 0)))) :=
      measurable_const.mul (measurable_const.sub (measurable_const.sub
        ((measurable_pi_apply 1).mul (Real.continuous_cos.measurable.comp (measurable_pi_apply 0)))))
    exact measurable_const.min (Real.continuous_sqrt.measurable.comp
      (measurable_const.max (hnum.div ((measurable_pi_apply 1).pow_const 2))))
  have hfP_m : Measurable (P.indicator fun q : Fin 2 → ℝ => ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1))) :=
    (ENNReal.continuous_ofReal.measurable.comp ((measurable_pi_apply 1).mul hsMax_m)).indicator hP_m
  have hcomp_eq := (hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding
    (P.indicator fun q : Fin 2 → ℝ => ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1)))).symm
  rw [← lintegral_indicator hP_m, hcomp_eq,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  have hprod := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun a : ℝ × ℝ => P.indicator (fun q => ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1))) (e2.symm a))
    (hfP_m.comp e2.symm.measurable).aemeasurable
  rw [hprod]
  have hinner : ∀ θ : ℝ,
      ∫⁻ ρ : ℝ, P.indicator (fun q => ENNReal.ofReal (q 1 * sMax τ' (q 0) (q 1))) (e2.symm (θ, ρ)) =
        (Ioo (-Real.pi / 2) (Real.pi / 2)).indicator
          (fun θ => ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ)) θ := by
    intro θ
    by_cases hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    · rw [Set.indicator_of_mem hθ, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext ρ
      by_cases hρ : ρ ∈ Ioo 0 (2 * Real.cos θ)
      · simp [Set.indicator, P, polarP, e2, hθ.1, hθ.2, hρ.1, hρ.2]
      · simp only [Set.indicator, P, polarP, e2, mem_setOf_eq, mem_Ioo] at hρ ⊢
        simp [hθ.1, hθ.2, hρ]
    · rw [Set.indicator_of_notMem hθ]
      have : ∀ ρ, e2.symm (θ, ρ) ∉ P := fun ρ h => hθ ⟨h.1, h.2.1⟩
      simp [this]
  simp_rw [hinner, lintegral_indicator measurableSet_Ioo]
  have hsplit : Ioo (-Real.pi / 2) (Real.pi / 2) =ᵐ[volume]
      ((Ioo (-Real.pi / 2) 0 ∪ Ioo 0 (Real.pi / 2)) : Set ℝ) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have : Ioo (-Real.pi / 2) (Real.pi / 2) \ ((Ioo (-Real.pi / 2) 0 : Set ℝ) ∪ Ioo 0 (Real.pi / 2)) = {0} := by
        ext t; simp only [mem_diff, mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · intro ⟨⟨hl, hr⟩, hn⟩
          have h1 : 0 ≤ t := by by_contra h; exact hn (Or.inl ⟨hl, lt_of_not_ge h⟩)
          have h2 : t ≤ 0 := by by_contra h; exact hn (Or.inr ⟨lt_of_not_ge h, hr⟩)
          linarith
        · rintro rfl; exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
      rw [this, measure_singleton]
    · have : ((Ioo (-Real.pi / 2) 0 : Set ℝ) ∪ Ioo 0 (Real.pi / 2)) \ Ioo (-Real.pi / 2) (Real.pi / 2) = ∅ := by
        ext t; simp only [mem_diff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) hn <;> exact hn (by linarith) (by linarith)
      rw [this, measure_empty]
  have hdisj : Disjoint (Ioo (-Real.pi / 2) 0) (Ioo 0 (Real.pi / 2)) :=
    Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj]
  have heven : ∫⁻ θ in Ioo (-Real.pi / 2) 0,
        ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ) =
      ∫⁻ θ in Ioo 0 (Real.pi / 2),
        ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ) := by
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (-Real.pi / 2) 0 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have := hmp_neg.setLIntegral_comp_preimage_emb (measurableEmbedding_neg)
      (fun θ => ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ))
      (Ioo 0 (Real.pi / 2))
    rw [hpre] at this
    refine Eq.trans ?_ this
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    change (∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ)) =
      ∫⁻ ρ in Ioo 0 (2 * Real.cos (-θ)), ENNReal.ofReal (ρ * sMax τ' (-θ) ρ)
    rw [Real.cos_neg]
    simp only [sMax, Real.cos_neg]
  rw [heven, two_mul]

private lemma T_Iic_eq_pdfT (τ : ℝ) :
    (ENNReal.ofReal ((2 * Real.pi) ^ 4))⁻¹ *
      volume {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ} =
      ∫⁻ x in Iic τ, ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x) := by
  have hpdf_supp : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → OMA.S_mo_510446_c2.pdfT x = 0 := by
    intro x hx; simp only [OMA.S_mo_510446_c2.pdfT]
    have h1 : ¬(-1 < x ∧ x < 1 / 2) := fun h => hx ⟨h.1, by linarith [h.2]⟩
    have h2 : ¬(1 / 2 ≤ x ∧ x < 1) := fun h => hx ⟨by linarith [h.1], h.2⟩
    rw [if_neg h1, if_neg h2]
  by_cases hτl : τ ≤ -1
  · have hemp : {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx; linarith [Tfun_gt_neg_one hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 (δ := x 5)]
    rw [hemp, measure_empty, mul_zero]
    symm
    have hpdf_m : Measurable OMA.S_mo_510446_c2.pdfT := by
      unfold OMA.S_mo_510446_c2.pdfT
      refine Measurable.ite (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1 / 2))
        (by fun_prop)
        (Measurable.ite (measurableSet_Ico (a := (1 / 2 : ℝ)) (b := 1)) (by fun_prop) measurable_const)
    exact (setLIntegral_eq_zero_iff' measurableSet_Iic
      (ENNReal.continuous_ofReal.measurable.comp hpdf_m).aemeasurable.restrict).mpr
      (Eventually.of_forall fun x hx => by
        simp [hpdf_supp x (fun h => by linarith [h.1, mem_Iic.mp hx])])
  · push_neg at hτl
    set τ' := min τ 1
    have hτ'_l : -1 < τ' := lt_min hτl (by norm_num)
    have hτ'_r : τ' ≤ 1 := min_le_right _ _
    have hset_clamp : {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ} =
        {x ∈ Ω | Tfun (x 0) (x 1) (x 5) ≤ τ'} := by
      ext x; simp only [mem_setOf_eq, τ', le_min_iff]
      constructor
      · intro ⟨hx, hle⟩; exact ⟨hx, hle, (Tfun_lt_one hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1).le⟩
      · intro ⟨hx, hle, _⟩; exact ⟨hx, hle⟩
    rw [hset_clamp]
    -- Reduce RHS to Ioo (-1) τ'
    have hrhs_eq : ∫⁻ x in Iic τ, ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x) =
        ∫⁻ x in Ioo (-1) τ', ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ τ' := by rw [ae_iff]; simp
      filter_upwards [hne] with x hxn
      by_cases hm : x ∈ Ioo (-1) τ'
      · have hle : x ≤ τ := le_trans hm.2.le (min_le_left _ _)
        simp [Set.indicator, hm, hle]
      · simp only [Set.indicator_of_notMem hm]
        by_cases hle : x ≤ τ
        · simp only [Set.indicator_of_mem (mem_Iic.mpr hle)]
          have hnot : x ∉ Ioo (-1 : ℝ) 1 := fun ⟨hlo, hhi⟩ => hm ⟨hlo,
            lt_of_le_of_ne (le_min hle hhi.le) hxn⟩
          simp [hpdf_supp x hnot]
        · simp [Set.indicator_of_notMem (show x ∉ Iic τ from hle)]
    rw [hrhs_eq]
    -- Now prove LHS = (2/π) * ∫⁻ θ in (0, π/2), ∫⁻ ρ in (0, 2 cos θ), ENNReal.ofReal (ρ * sMax τ' θ ρ)
    rw [T_LHS_to_Q1 τ', T_Q1_to_D τ', T_D_to_P τ', T_P_sym τ', ← mul_assoc, show ENNReal.ofReal (1 / Real.pi) * 2 = ENNReal.ofReal (2 / Real.pi) by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
    have hstep1 : ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ ρ in Ioo 0 (2 * Real.cos θ),
          ENNReal.ofReal (ρ * sMax τ' θ ρ) =
        ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ ρ in Ioo 0 (2 * Real.cos θ),
          ∫⁻ x in Ioo (-1) τ', ENNReal.ofReal (hRho x θ ρ) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
      exact setLIntegral_congr_fun measurableSet_Ioo (fun ρ hρ =>
        (hRho_x_integral hτ'_l.le hθ.1 hθ.2 hρ.1 hρ.2).symm)
    rw [hstep1]
    have hh_m : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (hRho p.1 p.2.1 p.2.2)) := by
      have hp1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
      have hp21 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have hp22 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
      have hlo : Continuous (fun p : ℝ × ℝ × ℝ => 1 - p.2.2 * Real.cos p.2.1) :=
        continuous_const.sub (hp22.mul (Real.continuous_cos.comp hp21))
      have hhi : Continuous (fun p : ℝ × ℝ × ℝ => 1 - p.2.2 * Real.cos p.2.1 + p.2.2 ^ 2 / 2) :=
        hlo.add ((hp22.pow 2).div_const 2)
      have hcond : MeasurableSet {p : ℝ × ℝ × ℝ |
          1 - p.2.2 * Real.cos p.2.1 < p.1 ∧ p.1 < 1 - p.2.2 * Real.cos p.2.1 + p.2.2 ^ 2 / 2} :=
        (isOpen_lt hlo hp1).measurableSet.inter (isOpen_lt hp1 hhi).measurableSet
      have hval_m : Measurable (fun p : ℝ × ℝ × ℝ => (Real.sqrt (2 * (p.1 - (1 - p.2.2 * Real.cos p.2.1))))⁻¹) :=
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul (hp1.measurable.sub hlo.measurable))).inv
      exact ENNReal.continuous_ofReal.measurable.comp (Measurable.ite hcond hval_m measurable_const)
    -- Swap (θ, ρ, x) -> (x, θ, ρ) via two lintegral_lintegral_swap calls
    have hswap1 : ∀ θ ∈ Ioo 0 (Real.pi / 2),
        ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ∫⁻ x in Ioo (-1) τ', ENNReal.ofReal (hRho x θ ρ) =
        ∫⁻ x in Ioo (-1) τ', ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ) :=
      fun θ _ => lintegral_lintegral_swap (hh_m.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioo hswap1]
    have hFm : Measurable (Function.uncurry fun θ x : ℝ =>
        ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ)) := by
      have h1m : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
      have h2m : Measurable (fun q : (ℝ × ℝ) × ℝ => 2 * Real.cos q.1.1) :=
        measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst))
      have hsetm : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < 2 * Real.cos q.1.1} :=
        (measurableSet_lt measurable_const h1m).inter (measurableSet_lt h1m h2m)
      let Sρ : Set ((ℝ × ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2 < 2 * Real.cos q.1.1}
      have hvalm : Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (hRho q.1.2 q.1.1 q.2)) := by
        have hq1 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2) := measurable_snd.comp measurable_fst
        have hq21 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.comp measurable_fst
        have hq22 : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
        have hlo_q : Measurable (fun q : (ℝ × ℝ) × ℝ => 1 - q.2 * Real.cos q.1.1) :=
          measurable_const.sub (hq22.mul (Real.continuous_cos.measurable.comp hq21))
        have hhi_q : Measurable (fun q : (ℝ × ℝ) × ℝ => 1 - q.2 * Real.cos q.1.1 + q.2 ^ 2 / 2) :=
          hlo_q.add ((hq22.pow_const 2).div_const 2)
        let Sx : Set ((ℝ × ℝ) × ℝ) :=
          {q | 1 - q.2 * Real.cos q.1.1 < q.1.2 ∧ q.1.2 < 1 - q.2 * Real.cos q.1.1 + q.2 ^ 2 / 2}
        have hSx_m : MeasurableSet Sx :=
          (measurableSet_lt hlo_q hq1).inter (measurableSet_lt hq1 hhi_q)
        have hbase : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (Real.sqrt (2 * (q.1.2 - (1 - q.2 * Real.cos q.1.1))))⁻¹) :=
          ENNReal.continuous_ofReal.measurable.comp
            (Real.continuous_sqrt.measurable.comp (measurable_const.mul (hq1.sub hlo_q))).inv
        have heq_v : (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (hRho q.1.2 q.1.1 q.2)) =
            Sx.indicator (fun q => ENNReal.ofReal (Real.sqrt (2 * (q.1.2 - (1 - q.2 * Real.cos q.1.1))))⁻¹) := by
          ext q
          by_cases hq : q ∈ Sx
          · rw [Set.indicator_apply, if_pos hq]; dsimp only [hRho]
            simp only [Sx, Set.mem_setOf_eq] at hq; rw [if_pos hq]
          · rw [Set.indicator_apply, if_neg hq]; dsimp only [hRho]
            simp only [Sx, Set.mem_setOf_eq] at hq; rw [if_neg hq, ENNReal.ofReal_zero]
        rw [heq_v]
        exact hbase.indicator hSx_m
      have hjm : Measurable (fun q : (ℝ × ℝ) × ℝ => Sρ.indicator (fun r => ENNReal.ofReal (hRho r.1.2 r.1.1 r.2)) q) :=
        hvalm.indicator hsetm
      have hprod : Measurable (fun p : ℝ × ℝ =>
          ∫⁻ ρ : ℝ, Sρ.indicator (fun r => ENNReal.ofReal (hRho r.1.2 r.1.1 r.2)) (p, ρ)) :=
        hjm.lintegral_prod_right' (ν := volume)
      have heqF : (fun p : ℝ × ℝ =>
            ∫⁻ ρ : ℝ, Sρ.indicator (fun r => ENNReal.ofReal (hRho r.1.2 r.1.1 r.2)) (p, ρ)) =
          (Function.uncurry fun θ x : ℝ => ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ)) := by
        ext ⟨θ, x⟩
        change (∫⁻ ρ : ℝ, Sρ.indicator (fun r => ENNReal.ofReal (hRho r.1.2 r.1.1 r.2)) ((θ, x), ρ)) =
          ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ)
        rw [← lintegral_indicator measurableSet_Ioo]
        congr 1
      rw [← heqF]
      exact hprod
    rw [lintegral_lintegral_swap (f := fun θ x => ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ)) hFm.aemeasurable]
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 / Real.pi))
      (fun x => ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ ρ in Ioo 0 (2 * Real.cos θ), ENNReal.ofReal (hRho x θ ρ))
      ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hxl : -1 < x := hx.1
    have hxr : x < 1 := lt_of_lt_of_le hx.2 hτ'_r
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ =>
      hRho_rho_integral hxl hxr hθ.1 hθ.2)]
    exact rhoInt_theta_integral hxl hxr

end OMA510446

open MeasureTheory Set in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_510446_c2.main := by
  refine ⟨OMA510446.det_part, ?_, ?_⟩
  · exact OMA510446.haar_exists_and_right_inv.1
  · letI : MeasurableSpace OMA510446.U3 := borel OMA510446.U3
    haveI : BorelSpace OMA510446.U3 := ⟨rfl⟩
    intro μ hprob hleft
    have hmap := OMA510446.coeSym_map_eq_nuU μ hprob hleft
    have hlam_law : Measure.map (fun V : OMA510446.U3 => ‖OMA.S_mo_510446_c2.coeSym V 2 2‖ ^ 2) μ =
        volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0)) := by
      have hlam_eq : (fun V : OMA510446.U3 => ‖OMA.S_mo_510446_c2.coeSym V 2 2‖ ^ 2) =
          (fun z : Fin 6 → ℂ => ‖z 5‖ ^ 2) ∘ (fun V => OMA510446.fromMat (OMA.S_mo_510446_c2.coeSym V)) := rfl
      have hfm : Measurable (fun V : OMA510446.U3 => OMA510446.fromMat (OMA.S_mo_510446_c2.coeSym V)) :=
        OMA510446.coeSym_fromMat_meas
      have hz5m : Measurable (fun z : Fin 6 → ℂ => ‖z 5‖ ^ 2) :=
        ((continuous_apply 5).norm.pow 2).measurable
      haveI : IsProbabilityMeasure OMA510446.nuU := OMA510446.isProb_nuU
      haveI : IsFiniteMeasure (OMA510446.nuU.map (fun z : Fin 6 → ℂ => ‖z 5‖ ^ 2)) :=
        Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          show (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0)) =
            (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) by
              ext x; by_cases h : 0 < x ∧ x < 1 <;> simp [Set.indicator, mem_Ioo, h],
          lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      rw [hlam_eq, ← Measure.map_map hz5m hfm, hmap]
      refine Measure.ext_of_Iic _ _ (fun τ => ?_)
      rw [Measure.map_apply hz5m measurableSet_Iic,
        withDensity_apply _ measurableSet_Iic]
      simp only [OMA510446.nuU, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply OMA510446.symVec_cont.measurable
          (measurableSet_Iic.preimage hz5m)]
      rw [Measure.restrict_apply' OMA510446.isOpen_Ω.measurableSet, ← OMA510446.volume_Ω_lam_Iic τ]
      congr 2; ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq]
      constructor
      · rintro ⟨hle, hx⟩
        have hnw : ‖OMA510446.symVec x 5‖ ^ 2 = x 0 := by
          simp [OMA510446.symVec, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx.1.le]
        exact ⟨hx, by linarith⟩
      · rintro ⟨hx, hle⟩
        have hnw : ‖OMA510446.symVec x 5‖ ^ 2 = x 0 := by
          simp [OMA510446.symVec, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx.1.le]
        exact ⟨by linarith, hx⟩
    refine ⟨hlam_law, ?_, ?_⟩
    · -- Law of Re Tr(S S†) = 1 + λ
      have htr_eq : (fun V : OMA510446.U3 =>
          ((OMA.S_mo_510446_c2.trunc (OMA.S_mo_510446_c2.coeSym V) *
            (OMA.S_mo_510446_c2.trunc (OMA.S_mo_510446_c2.coeSym V)).conjTranspose).trace).re) =
          (fun t : ℝ => 1 + t) ∘ (fun V : OMA510446.U3 => ‖OMA.S_mo_510446_c2.coeSym V 2 2‖ ^ 2) := by
        ext V
        have hU : OMA.S_mo_510446_c2.coeSym V ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
          rw [OMA.S_mo_510446_c2.coeSym]
          exact Submonoid.mul_mem _ V.2 (Matrix.transpose_mem_unitaryGroup_iff.mpr V.2)
        have h := congrArg Complex.re (OMA510446.det_part _ hU).2.2.1
        simpa [← Complex.ofReal_pow] using h
      have hlam_m : Measurable (fun V : OMA510446.U3 => ‖OMA.S_mo_510446_c2.coeSym V 2 2‖ ^ 2) :=
        (((continuous_apply (5 : Fin 6) : Continuous fun z : Fin 6 → ℂ => z 5).norm.pow 2).measurable).comp
          OMA510446.coeSym_fromMat_meas
      have hadd_m : Measurable (fun t : ℝ => 1 + t) := (continuous_const.add continuous_id).measurable
      haveI : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          show (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0)) =
            (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) by
              ext x; by_cases h : 0 < x ∧ x < 1 <;> simp [Set.indicator, mem_Ioo, h],
          lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      haveI : IsFiniteMeasure ((volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0))).map (fun t : ℝ => 1 + t)) :=
        Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 1 < x ∧ x < 2 then 1 else 0))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          show (fun x : ℝ => ENNReal.ofReal (if 1 < x ∧ x < 2 then 1 else 0)) =
            (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) by
              ext x; by_cases h : 1 < x ∧ x < 2 <;> simp [Set.indicator, mem_Ioo, h],
          lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      rw [htr_eq, ← Measure.map_map hadd_m hlam_m, hlam_law]
      refine Measure.ext_of_Iic _ _ (fun τ => ?_)
      rw [Measure.map_apply hadd_m measurableSet_Iic,
        withDensity_apply _ (measurableSet_Iic.preimage (by fun_prop)),
        withDensity_apply _ measurableSet_Iic]
      have hmp := measurePreserving_add_left (volume : Measure ℝ) 1
      have hpre : ((1 + ·) ⁻¹' Iic τ) = Iic (τ - 1) := by
        ext t; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
      rw [hpre]
      have h := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft 1)
        (fun x : ℝ => ENNReal.ofReal (if 1 < x ∧ x < 2 then 1 else 0)) (Iic τ)
      rw [hpre] at h
      rw [← h]
      refine setLIntegral_congr_fun measurableSet_Iic (fun t _ => ?_)
      congr 1; simp only [show (1 < 1 + t ∧ 1 + t < 2) ↔ (0 < t ∧ t < 1) by constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩]
    · -- Law of T
      have hT_eq : (fun V : OMA510446.U3 => OMA.S_mo_510446_c2.twistedTrace (OMA.S_mo_510446_c2.trunc (OMA.S_mo_510446_c2.coeSym V))) =
          (fun z : Fin 6 → ℂ => OMA.S_mo_510446_c2.twistedTrace (OMA.S_mo_510446_c2.trunc (OMA510446.toMat z))) ∘
            (fun V => OMA510446.fromMat (OMA.S_mo_510446_c2.coeSym V)) := by
        ext V; congr 1
        have hsym : (OMA.S_mo_510446_c2.coeSym V).IsSymm := by
          change (V.1 * V.1.transpose).transpose = V.1 * V.1.transpose
          simp [Matrix.transpose_mul]
        exact congrArg OMA.S_mo_510446_c2.trunc (OMA510446.toMat_fromMat hsym).symm
      have hfm : Measurable (fun V : OMA510446.U3 => OMA510446.fromMat (OMA.S_mo_510446_c2.coeSym V)) :=
        OMA510446.coeSym_fromMat_meas
      have hTm : Measurable (fun z : Fin 6 → ℂ =>
          OMA.S_mo_510446_c2.twistedTrace (OMA.S_mo_510446_c2.trunc (OMA510446.toMat z))) := by
        refine Continuous.measurable ?_
        unfold OMA.S_mo_510446_c2.twistedTrace OMA.S_mo_510446_c2.trunc OMA.S_mo_510446_c2.pauliZ OMA510446.toMat
        simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        fun_prop
      haveI : IsProbabilityMeasure OMA510446.nuU := OMA510446.isProb_nuU
      haveI : IsFiniteMeasure (OMA510446.nuU.map (fun z : Fin 6 → ℂ =>
          OMA.S_mo_510446_c2.twistedTrace (OMA.S_mo_510446_c2.trunc (OMA510446.toMat z)))) :=
        Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hle2 : ∀ x : ℝ, ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x) ≤
            (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal 2) x := fun x => by
          unfold OMA.S_mo_510446_c2.pdfT
          by_cases h1 : -1 < x ∧ x < 1 / 2
          · rw [if_pos h1, Set.indicator_of_mem (show x ∈ Ioo (-1 : ℝ) 1 from ⟨h1.1, by linarith [h1.2]⟩)]
            exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg (2 * (1 - x))])
          · rw [if_neg h1]
            by_cases h2 : 1 / 2 ≤ x ∧ x < 1
            · rw [if_pos h2, Set.indicator_of_mem (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [h2.1], h2.2⟩)]
              exact ENNReal.ofReal_le_ofReal (by
                have : Real.sqrt (2 * (1 - x)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [h2.1])
                linarith [Real.sqrt_one])
            · rw [if_neg h2, ENNReal.ofReal_zero]; exact bot_le
        calc ∫⁻ x : ℝ, ENNReal.ofReal (OMA.S_mo_510446_c2.pdfT x)
            ≤ ∫⁻ x : ℝ, (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal 2) x := lintegral_mono hle2
          _ = ENNReal.ofReal 2 * volume (Ioo (-1 : ℝ) 1) := by
                rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      rw [hT_eq, ← Measure.map_map hTm hfm, hmap]
      refine Measure.ext_of_Iic _ _ (fun τ => ?_)
      rw [Measure.map_apply hTm measurableSet_Iic,
        withDensity_apply _ measurableSet_Iic]
      simp only [OMA510446.nuU, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply OMA510446.symVec_cont.measurable
          (measurableSet_Iic.preimage hTm)]
      rw [Measure.restrict_apply' OMA510446.isOpen_Ω.measurableSet, ← OMA510446.T_Iic_eq_pdfT τ]
      congr 2; ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq]
      constructor
      · rintro ⟨hle, hx⟩
        have := OMA510446.twistedTrace_symVec hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.1.le
        exact ⟨hx, by simpa [OMA510446.Tfun, this] using hle⟩
      · rintro ⟨hx, hle⟩
        have := OMA510446.twistedTrace_symVec hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.1.le
        exact ⟨by simpa [OMA510446.Tfun, this] using hle, hx⟩
