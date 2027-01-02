import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H2_R2

-- Step wp-cartan-hadamard-conjecture.R1.H2.R2.H1: hypothesis H1 of reduction wp-cartan-hadamard-conjecture.R1.H2.R2
-- Credit: @granaria

open MeasureTheory
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Matrix

namespace OMA.P_wp_cartan_hadamard_conjecture_R1_H2_R2_H1

open OMA.S_wp_cartan_hadamard_conjecture

private lemma metricPair_smul {n : ℕ} (g : MetricTensor n) (x v : Vector n) (s : ℝ) :
    metricPair g x (s • v) (s • v) = s ^ 2 * metricPair g x v v := by
  unfold metricPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma real_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma linearIsometryEquiv_abs_det_eq_one {n : ℕ}
    (e : Vector n ≃ₗᵢ[ℝ] Vector n) :
    |LinearMap.det (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n)| = 1 := by
  have himg : (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n) '' Metric.ball (0 : Vector n) 1 =
      Metric.ball (0 : Vector n) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right] using hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [Metric.mem_ball, dist_zero_right] using hy
  have hmeas := Measure.addHaar_image_linearMap (volume : Measure (Vector n))
    (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n) (Metric.ball (0 : Vector n) 1)
  rw [himg] at hmeas
  have hpos : volume (Metric.ball (0 : Vector n) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Vector n) zero_lt_one).ne'
  have hlt : volume (Metric.ball (0 : Vector n) 1) ≠ ⊤ :=
    (Metric.isBounded_ball.measure_lt_top).ne
  have h1 : (1 : ℝ≥0∞) * volume (Metric.ball (0 : Vector n) 1) =
      ENNReal.ofReal |LinearMap.det (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n)| *
        volume (Metric.ball (0 : Vector n) 1) := by
    simpa [one_mul] using hmeas
  have hof : ENNReal.ofReal |LinearMap.det (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n)| = 1 :=
    ((ENNReal.mul_left_inj hpos hlt).mp h1).symm
  have hnn : 0 ≤ |LinearMap.det (e.toLinearEquiv : Vector n →ₗ[ℝ] Vector n)| := abs_nonneg _
  rw [← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp hof

/-- Spectral whitening linear equivalence `B : Vector n ≃ₗ[ℝ] Vector n` associated to a
positive-definite matrix `G`, satisfying `‖B v‖ ^ 2 = ∑ i, ∑ j, v i * G i j * v j` and
`|det B| = Real.sqrt G.det`. -/
private noncomputable def whiteningEquiv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) : Vector n ≃ₗ[ℝ] Vector n :=
  let hH := hG.isHermitian
  let D : Vector n ≃ₗ[ℝ] Vector n :=
    { toFun := fun w => WithLp.toLp 2 (fun k => Real.sqrt (hH.eigenvalues k) * w k)
      invFun := fun w => WithLp.toLp 2 (fun k => (Real.sqrt (hH.eigenvalues k))⁻¹ * w k)
      map_add' := fun u v => by
        ext k
        simp [mul_add]
      map_smul' := fun r u => by
        ext k
        simp [mul_left_comm]
      left_inv := fun w => by
        ext k
        have hpos : Real.sqrt (hH.eigenvalues k) ≠ 0 :=
          (Real.sqrt_pos.mpr (hG.eigenvalues_pos k)).ne'
        simp [← mul_assoc, inv_mul_cancel₀ hpos]
      right_inv := fun w => by
        ext k
        have hpos : Real.sqrt (hH.eigenvalues k) ≠ 0 :=
          (Real.sqrt_pos.mpr (hG.eigenvalues_pos k)).ne'
        simp [← mul_assoc, mul_inv_cancel₀ hpos] }
  hH.eigenvectorBasis.repr.toLinearEquiv.trans D

private lemma whiteningEquiv_norm_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) (v : Vector n) :
    ‖whiteningEquiv G hG v‖ ^ 2 = ∑ i, ∑ j, v i * G i j * v j := by
  let hH := hG.isHermitian
  let b := hH.eigenvectorBasis
  have hnorm : ‖whiteningEquiv G hG v‖ ^ 2 = ∑ k, hH.eigenvalues k * (b.repr v k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [whiteningEquiv, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hG.eigenvalues_pos k).le]
    rfl
  rw [hnorm]
  -- Express `G *ᵥ v` in the eigenbasis `b`
  have hv_sum : v = ∑ k, (b.repr v k) • b k := (b.sum_repr v).symm
  have hGv : WithLp.toLp 2 (G *ᵥ v.ofLp) = ∑ k, (b.repr v k * hH.eigenvalues k) • b k := by
    have h1 : v.ofLp = ∑ k, (b.repr v k) • (b k).ofLp := by
      conv_lhs => rw [hv_sum]
      ext i
      simp
    rw [h1, Matrix.mulVec_sum]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_smul, WithLp.ofLp_sum, PiLp.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heig := congrFun (hH.mulVec_eigenvectorBasis k) i
    simp only [Pi.smul_apply, smul_eq_mul] at heig
    change (b.repr v k) * (G *ᵥ (hH.eigenvectorBasis k).ofLp) i =
      (b.repr v k * hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp i
    rw [heig]
    ring
  have hinner_lhs : ⟪v, WithLp.toLp 2 (G *ᵥ v.ofLp)⟫ = ∑ i, ∑ j, v i * G i j * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinner_rhs : ⟪v, WithLp.toLp 2 (G *ᵥ v.ofLp)⟫ =
      ∑ k, hH.eigenvalues k * (b.repr v k) ^ 2 := by
    have horth : ∀ l k : Fin n, ⟪b l, b k⟫ = if l = k then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    rw [hGv]
    have hsplit : ⟪v, ∑ k, (b.repr v k * hH.eigenvalues k) • b k⟫ =
        ⟪∑ l, (b.repr v l) • b l, ∑ k, (b.repr v k * hH.eigenvalues k) • b k⟫ :=
      congrArg (fun u => ⟪u, ∑ k, (b.repr v k * hH.eigenvalues k) • b k⟫) hv_sum
    rw [hsplit, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, horth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [← hinner_rhs, hinner_lhs]

private lemma whiteningEquiv_abs_det {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) :
    |LinearMap.det (whiteningEquiv G hG : Vector n →ₗ[ℝ] Vector n)| = Real.sqrt G.det := by
  let hH := hG.isHermitian
  let D : Vector n ≃ₗ[ℝ] Vector n :=
    { toFun := fun w => WithLp.toLp 2 (fun k => Real.sqrt (hH.eigenvalues k) * w k)
      invFun := fun w => WithLp.toLp 2 (fun k => (Real.sqrt (hH.eigenvalues k))⁻¹ * w k)
      map_add' := fun u v => by ext k; simp [mul_add]
      map_smul' := fun r u => by ext k; simp [mul_left_comm]
      left_inv := fun w => by
        ext k
        have hpos : Real.sqrt (hH.eigenvalues k) ≠ 0 :=
          (Real.sqrt_pos.mpr (hG.eigenvalues_pos k)).ne'
        simp [← mul_assoc, inv_mul_cancel₀ hpos]
      right_inv := fun w => by
        ext k
        have hpos : Real.sqrt (hH.eigenvalues k) ≠ 0 :=
          (Real.sqrt_pos.mpr (hG.eigenvalues_pos k)).ne'
        simp [← mul_assoc, mul_inv_cancel₀ hpos] }
  have hcomp : (whiteningEquiv G hG : Vector n →ₗ[ℝ] Vector n) =
      (D : Vector n →ₗ[ℝ] Vector n).comp
        (hH.eigenvectorBasis.repr.toLinearEquiv : Vector n →ₗ[ℝ] Vector n) := rfl
  rw [hcomp, LinearMap.det_comp, abs_mul,
    linearIsometryEquiv_abs_det_eq_one hH.eigenvectorBasis.repr, mul_one]
  -- Compute `det D` via the standard basis `EuclideanSpace.basisFun (Fin n) ℝ`
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (D : Vector n →ₗ[ℝ] Vector n) =
      Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, e, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.single_apply, Matrix.diagonal_apply, D]
    split_ifs with h
    · subst h; simp
    · simp
  rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]
  have hprod_nn : 0 ≤ ∏ k : Fin n, Real.sqrt (hH.eigenvalues k) :=
    Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
  rw [abs_of_nonneg hprod_nn, ← real_sqrt_prod Finset.univ _ (fun k _ => (hG.eigenvalues_pos k).le)]
  simp [hH.det_eq_prod_eigenvalues]

private lemma coordinateDerivative_affine {n : ℕ} (a : ℝ) (x₀ x : Vector n) (i : Fin n) :
    coordinateDerivative i (fun y : Vector n => a * (y i - x₀ i)) x = a := by
  unfold coordinateDerivative
  let p : Vector n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfd : HasFDerivAt (fun y : Vector n => a * (y i - x₀ i)) (a • p) x := by
    have h1 : HasFDerivAt (fun y : Vector n => y i) p x := p.hasFDerivAt
    have h2 : HasFDerivAt (fun y : Vector n => y i - x₀ i) p x := h1.sub_const (x₀ i)
    simpa [smul_eq_mul] using h2.const_mul a
  rw [hfd.fderiv]
  simp [p, EuclideanSpace.proj]

end OMA.P_wp_cartan_hadamard_conjecture_R1_H2_R2_H1

theorem OMA.solution : OMA.R_wp_cartan_hadamard_conjecture_R1_H2_R2.H1 := by
  classical
  open OMA.S_wp_cartan_hadamard_conjecture OMA.P_wp_cartan_hadamard_conjecture_R1_H2_R2_H1 in
  intro n g hn5 A ⟨G, x₀, R, hG, hR, hrad, hvd, hA⟩
  set q : Vector n → ℝ := fun v => ∑ i, ∑ j, v i * G i j * v j
  set U : Set (Vector n) := {x : Vector n | q (x - x₀) < R ^ 2}
  set K : Set (Vector n) := {x : Vector n | q (x - x₀) ≤ R ^ 2}
  set B : Vector n ≃ₗ[ℝ] Vector n := whiteningEquiv G hG
  have hBq : ∀ v : Vector n, ‖B v‖ ^ 2 = q v := whiteningEquiv_norm_sq G hG
  have hBdet : |LinearMap.det (B : Vector n →ₗ[ℝ] Vector n)| = Real.sqrt G.det :=
    whiteningEquiv_abs_det G hG
  have hdet_pos : 0 < G.det := hG.det_pos
  have hsqrt_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hdet_pos
  have hBsymm_det : |LinearMap.det (B.symm : Vector n →ₗ[ℝ] Vector n)| = (Real.sqrt G.det)⁻¹ := by
    rw [LinearEquiv.det_coe_symm, abs_inv, hBdet]
  -- Affine homeomorphism `T x = B (x - x₀)`
  let T : Vector n ≃ₜ Vector n :=
    (Homeomorph.subRight x₀).trans B.toContinuousLinearEquiv.toHomeomorph
  have hT_apply : ∀ x : Vector n, T x = B (x - x₀) := fun _ => rfl
  have hU_eq : U = T ⁻¹' Metric.ball (0 : Vector n) R := by
    ext x
    simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right, hT_apply]
    rw [← hBq (x - x₀)]
    constructor
    · intro h
      nlinarith [norm_nonneg (B (x - x₀)), hR]
    · intro h
      nlinarith [norm_nonneg (B (x - x₀)), hR]
  have hK_eq : K = T ⁻¹' Metric.closedBall (0 : Vector n) R := by
    ext x
    simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      hT_apply]
    rw [← hBq (x - x₀)]
    constructor
    · intro h
      nlinarith [norm_nonneg (B (x - x₀)), hR]
    · intro h
      nlinarith [norm_nonneg (B (x - x₀)), hR]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact Metric.isOpen_ball.preimage T.continuous
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  -- Measure preimage formula for `T`
  have hvol_T : ∀ s : Set (Vector n),
      volume (T ⁻¹' s) = ENNReal.ofReal (Real.sqrt G.det)⁻¹ * volume s := by
    intro s
    have hpre : T ⁻¹' s = (fun x => x + (-x₀)) ⁻¹' (B ⁻¹' s) := by
      ext x
      simp [hT_apply, sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right, Measure.addHaar_preimage_linearEquiv, hBsymm_det]
  -- Boundary `K \ U` has Lebesgue measure zero, hence `volume.restrict A = volume.restrict U`
  have hKU_zero : volume (K \ U) = 0 := by
    have hsdiff : K \ U = T ⁻¹' Metric.sphere (0 : Vector n) R := by
      rw [hK_eq, hU_eq, ← Set.preimage_sdiff, Metric.closedBall_sdiff_ball]
    rw [hsdiff, hvol_T, Measure.addHaar_sphere_of_ne_zero volume (0 : Vector n) hR.ne', mul_zero]
  have hrestrict : volume.restrict A = volume.restrict U := by
    rcases hA with rfl | rfl
    · rfl
    · apply Measure.restrict_congr_set
      rw [ae_eq_set]
      refine ⟨hKU_zero, ?_⟩
      have hsub : U ⊆ K := fun x (hx : q (x - x₀) < R ^ 2) => le_of_lt hx
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  -- Exact volume of `U` and `metricVolume g A`
  have hfinrank : Module.finrank ℝ (Vector n) = n := finrank_euclideanSpace_fin
  have hvol_U : volume U =
      ENNReal.ofReal (Real.sqrt G.det)⁻¹ *
        (ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1)) := by
    rw [hU_eq, hvol_T, Measure.addHaar_ball_of_pos volume (0 : Vector n) hR, hfinrank]
  have hball_lt_top : volume (Metric.ball (0 : Vector n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hball_pos : 0 < volume (Metric.ball (0 : Vector n) 1) :=
    Metric.measure_ball_pos volume (0 : Vector n) zero_lt_one
  have hvol_U_lt_top : volume U < ⊤ := by
    rw [hvol_U]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt_top)
  have hmvol : metricVolume g A =
      ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1) := by
    unfold metricVolume
    rw [hrestrict]
    have hcongr : ∫⁻ x in U, ENNReal.ofReal (volumeDensity g x) =
        ∫⁻ _ in U, ENNReal.ofReal (Real.sqrt G.det) :=
      setLIntegral_congr_fun hU_meas (fun x hx => by rw [hvd x hx])
    rw [hcongr, setLIntegral_const, hvol_U, ← mul_assoc,
      ← ENNReal.ofReal_mul hsqrt_pos.le, mul_inv_cancel₀ hsqrt_pos.ne',
      ENNReal.ofReal_one, one_mul]
  -- Smooth radial test fields `X_c` for every `c ∈ (0, 1)`
  have hperim_ge_c : ∀ c : ℝ, 0 < c → c < 1 →
      ENNReal.ofReal c * (ENNReal.ofReal ((n : ℝ) / R) * metricVolume g A) ≤ perimeter g A := by
    intro c hc0 hc1
    have hRc : R < R / c := (lt_div_iff₀ hc0).mpr (by nlinarith)
    let bfn : ContDiffBump (0 : Vector n) := ⟨R, R / c, hR, hRc⟩
    let φ : Vector n → ℝ := fun x => bfn (T x)
    let X : Vector n → Vector n := fun x => ((c / R) * φ x) • (x - x₀)
    have hT_smooth : ContDiff ℝ ∞ T := by
      have hTeq : (T : Vector n → Vector n) = fun x => B.toContinuousLinearMap (x - x₀) := rfl
      rw [hTeq]
      exact B.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hφ_smooth : ContDiff ℝ ∞ φ := bfn.contDiff.comp hT_smooth
    have hX_smooth : ContDiff ℝ ∞ X :=
      (contDiff_const.mul hφ_smooth).smul (contDiff_id.sub contDiff_const)
    have hX_compact : HasCompactSupport X := by
      have hK_cpt : IsCompact (T ⁻¹' tsupport (bfn : Vector n → ℝ)) := by
        rw [show T ⁻¹' tsupport (bfn : Vector n → ℝ) = T.symm '' tsupport (bfn : Vector n → ℝ) by
          ext x; simp [T.symm_apply_eq]]
        exact bfn.hasCompactSupport.image T.symm.continuous
      refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx => ?_
      change T x ∈ tsupport (bfn : Vector n → ℝ)
      apply subset_tsupport
      rw [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      simp [X, φ, h0]
    have hX_norm : ∀ x : Vector n, metricPair g x (X x) (X x) ≤ 1 := by
      intro x
      change metricPair g x (((c / R) * φ x) • (x - x₀)) (((c / R) * φ x) • (x - x₀)) ≤ 1
      rw [metricPair_smul]
      by_cases hle : R / c ≤ ‖B (x - x₀)‖
      · have hφ0 : φ x = 0 := bfn.zero_of_le_dist (by simpa [bfn, dist_zero_right, hT_apply] using hle)
        simp [hφ0]
      · push Not at hle
        have hq_nn : 0 ≤ q (x - x₀) := by rw [← hBq]; positivity
        have hq_le : q (x - x₀) ≤ (R / c) ^ 2 := by
          rw [← hBq]
          exact pow_le_pow_left₀ (norm_nonneg _) hle.le 2
        have hφ0 : 0 ≤ φ x := bfn.nonneg
        have hφ1 : φ x ≤ 1 := bfn.le_one
        have hcR_nn : 0 ≤ c / R := div_nonneg hc0.le hR.le
        have hcoeff : ((c / R) * φ x) ^ 2 ≤ (c / R) ^ 2 := by
          apply pow_le_pow_left₀ (mul_nonneg hcR_nn hφ0)
          nlinarith
        calc
          ((c / R) * φ x) ^ 2 * metricPair g x (x - x₀) (x - x₀)
              ≤ ((c / R) * φ x) ^ 2 * q (x - x₀) :=
            mul_le_mul_of_nonneg_left (hrad x) (sq_nonneg _)
          _ ≤ (c / R) ^ 2 * (R / c) ^ 2 :=
            mul_le_mul hcoeff hq_le hq_nn (sq_nonneg _)
          _ = 1 := by
            field_simp [hc0.ne', hR.ne']
    -- Pointwise divergence on `U`
    have hdiv_U : ∀ x ∈ U,
        ∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
          (n : ℝ) * (Real.sqrt G.det * (c / R)) := by
      intro x hx
      have hterm : ∀ i : Fin n,
          coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
            Real.sqrt G.det * (c / R) := by
        intro i
        have hev : (fun y => volumeDensity g y * X y i) =ᶠ[nhds x]
            (fun y => (Real.sqrt G.det * (c / R)) * (y i - x₀ i)) := by
          refine Filter.mem_of_superset (hU_open.mem_nhds hx) fun y hy => ?_
          have hφy : φ y = 1 := by
            apply bfn.one_of_mem_closedBall
            rw [hU_eq] at hy
            exact Metric.ball_subset_closedBall hy
          change volumeDensity g y * (((c / R) * φ y) • (y - x₀)) i =
            (Real.sqrt G.det * (c / R)) * (y i - x₀ i)
          rw [hvd y hy, hφy, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          ring
        unfold coordinateDerivative
        rw [hev.fderiv_eq]
        exact coordinateDerivative_affine (Real.sqrt G.det * (c / R)) x₀ x i
      simp [hterm]
    -- Integral over `A`
    have hint : ∫ x in A, ∑ i, coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
        volume.real U * ((n : ℝ) * (Real.sqrt G.det * (c / R))) := by
      rw [hrestrict, setIntegral_congr_fun hU_meas hdiv_U, setIntegral_const, smul_eq_mul]
    have hmem : ENNReal.ofReal
        (∫ x in A, ∑ i, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) ≤
        perimeter g A :=
      le_sSup ⟨X, hX_smooth, hX_compact, hX_norm, rfl⟩
    rw [hint] at hmem
    have hcalc : ENNReal.ofReal (volume.real U * ((n : ℝ) * (Real.sqrt G.det * (c / R)))) =
        ENNReal.ofReal c * (ENNReal.ofReal ((n : ℝ) / R) * metricVolume g A) := by
      rw [ENNReal.ofReal_mul measureReal_nonneg,
        measureReal_def, ENNReal.ofReal_toReal hvol_U_lt_top.ne, hvol_U, hmvol]
      have hfactor : (n : ℝ) * (Real.sqrt G.det * (c / R)) =
          Real.sqrt G.det * (c * ((n : ℝ) / R)) := by ring
      rw [hfactor, ENNReal.ofReal_mul hsqrt_pos.le,
        ENNReal.ofReal_mul hc0.le]
      have hinv : ENNReal.ofReal (Real.sqrt G.det)⁻¹ * ENNReal.ofReal (Real.sqrt G.det) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
          inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one]
      calc
        ENNReal.ofReal (Real.sqrt G.det)⁻¹ *
            (ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1)) *
            (ENNReal.ofReal (Real.sqrt G.det) * (ENNReal.ofReal c * ENNReal.ofReal ((n : ℝ) / R)))
            = (ENNReal.ofReal (Real.sqrt G.det)⁻¹ * ENNReal.ofReal (Real.sqrt G.det)) *
              (ENNReal.ofReal c * (ENNReal.ofReal ((n : ℝ) / R) *
                (ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1)))) := by ring
        _ = ENNReal.ofReal c * (ENNReal.ofReal ((n : ℝ) / R) *
              (ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1))) := by
            rw [hinv, one_mul]
    rw [← hcalc]
    exact hmem
  -- Let `c → 1⁻` to conclude `ENNReal.ofReal ((n : ℝ) / R) * metricVolume g A ≤ perimeter g A`
  set M : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / R) * metricVolume g A
  have hM_lt_top : M < ⊤ := by
    rw [show M = ENNReal.ofReal ((n : ℝ) / R) * metricVolume g A from rfl, hmvol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt_top)
  have hM_le : M ≤ perimeter g A := by
    by_contra hlt
    push Not at hlt
    have hp_lt_top : perimeter g A < ⊤ := hlt.trans hM_lt_top
    have hpm : (perimeter g A).toReal < M.toReal :=
      (ENNReal.toReal_lt_toReal hp_lt_top.ne hM_lt_top.ne).mpr hlt
    have hm_pos : 0 < M.toReal := by
      have hp_nn : 0 ≤ (perimeter g A).toReal := ENNReal.toReal_nonneg
      linarith
    set c : ℝ := ((perimeter g A).toReal + M.toReal) / (2 * M.toReal)
    have hc0 : 0 < c := by
      apply div_pos
      · linarith [ENNReal.toReal_nonneg (a := perimeter g A)]
      · linarith
    have hc1 : c < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hle_c := hperim_ge_c c hc0 hc1
    have hstrict : perimeter g A < ENNReal.ofReal c * M := by
      rw [← ENNReal.ofReal_toReal hp_lt_top.ne, ← ENNReal.ofReal_toReal hM_lt_top.ne,
        ← ENNReal.ofReal_mul hc0.le]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      have hcm : c * M.toReal = ((perimeter g A).toReal + M.toReal) / 2 := by
        dsimp [c]
        field_simp [hm_pos.ne']
      linarith
    exact not_lt_of_ge hle_c hstrict
  -- Multiply by `ENNReal.ofReal R`, raise to the `n`-th power, and cancel `ENNReal.ofReal (R ^ n)`
  have hstep1 : (n : ℝ≥0∞) * metricVolume g A ≤ ENNReal.ofReal R * perimeter g A := by
    have hmul := mul_le_mul_right hM_le (ENNReal.ofReal R)
    have hleft : ENNReal.ofReal R * M = (n : ℝ≥0∞) * metricVolume g A := by
      dsimp [M]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ _ hR.ne',
        ENNReal.ofReal_natCast]
    rwa [hleft] at hmul
  have hpow : ((n : ℝ≥0∞) * metricVolume g A) ^ n ≤ (ENNReal.ofReal R * perimeter g A) ^ n :=
    pow_le_pow_left' hstep1 n
  rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow hR.le] at hpow
  have hn_split : metricVolume g A ^ n = metricVolume g A * metricVolume g A ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hn_split] at hpow
  nth_rw 1 [hmvol] at hpow
  have hrearr :
      ENNReal.ofReal (R ^ n) *
          ((n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) * metricVolume g A ^ (n - 1)) ≤
        ENNReal.ofReal (R ^ n) * perimeter g A ^ n := by
    calc
      ENNReal.ofReal (R ^ n) *
          ((n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) * metricVolume g A ^ (n - 1))
          = (n : ℝ≥0∞) ^ n *
            (ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : Vector n) 1) *
              metricVolume g A ^ (n - 1)) := by ring
      _ ≤ ENNReal.ofReal (R ^ n) * perimeter g A ^ n := hpow
  have hRn_ne_zero : ENNReal.ofReal (R ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
  have hinv : (ENNReal.ofReal (R ^ n))⁻¹ * ENNReal.ofReal (R ^ n) = 1 :=
    ENNReal.inv_mul_cancel hRn_ne_zero ENNReal.ofReal_ne_top
  have hfin := mul_le_mul_right hrearr (ENNReal.ofReal (R ^ n))⁻¹
  rw [← mul_assoc (ENNReal.ofReal (R ^ n))⁻¹, hinv, one_mul,
    ← mul_assoc (ENNReal.ofReal (R ^ n))⁻¹, hinv, one_mul] at hfin
  exact hfin
