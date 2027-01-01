import OMAStatements.S_mo_86356_c2
import Mathlib

namespace WishartLower
open MeasureTheory ProbabilityTheory Matrix

/-- A nonzero polynomial is almost surely nonzero at a point with independent standard Gaussian coordinates. -/
private lemma ae_ne : ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ), q ≠ 0 →
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1), MvPolynomial.eval x q ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro q hq
    refine Filter.Eventually.of_forall fun x hx => hq ?_
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) q
    simpa using hx
  | succ n ih =>
    intro q hq
    have hQ : MvPolynomial.finSuccEquiv ℝ n q ≠ 0 := by simpa using hq
    have hc := ih _ (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0
    have key : ∀ᵐ z ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
        MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n+1) → ℝ) q ≠ 0 := by
      have hm : Measurable fun z : ℝ × (Fin n → ℝ) =>
          MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n+1) → ℝ) q := by
        refine (MvPolynomial.continuous_eval q).measurable.comp ?_
        refine measurable_pi_iff.mpr fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_fst
        · simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd (α := ℝ) (β := Fin n → ℝ))
      have hs : MeasurableSet {z : ℝ × (Fin n → ℝ) |
          MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n+1) → ℝ) q ≠ 0} :=
        (hm (measurableSet_singleton 0)).compl
      rw [Measure.ae_prod_iff_ae_ae hs, Measure.ae_ae_comm hs]
      filter_upwards [hc] with y hy
      have hr : (MvPolynomial.finSuccEquiv ℝ n q).map (MvPolynomial.eval y) ≠ 0 := by
        intro h0
        apply hy
        have := congrArg (fun r => Polynomial.coeff r (MvPolynomial.finSuccEquiv ℝ n q).natDegree) h0
        simpa [Polynomial.coeff_map] using this
      have hf := Polynomial.finite_setOfPred_isRoot hr
      rw [ae_iff]
      refine measure_mono_null ?_ (hf.measure_zero _)
      intro t ht
      simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht ⊢
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht
      exact ht
    have := mp.quasiMeasurePreserving.ae key
    filter_upwards [this] with x hx
    have e : (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).1
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).2 : Fin (n+1) → ℝ) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rwa [e] at hx

private lemma ae_det {n p : ℕ} (hpn : p ≤ n) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (hI : iIndepFun (fun (ij : Fin n × Fin p) ω => X ω ij.1 ij.2) P)
    (hL : ∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ((X ω)ᵀ * X ω).det ≠ 0 := by
  let e := Fintype.equivFin (Fin n × Fin p)
  let Z : Matrix (Fin n) (Fin p) (MvPolynomial (Fin (Fintype.card (Fin n × Fin p))) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (e (i, j))
  have hev : ∀ x, MvPolynomial.eval x (Zᵀ * Z).det =
      ((Matrix.of fun i j => x (e (i, j)))ᵀ * (Matrix.of fun i j => x (e (i, j)) :
        Matrix (Fin n) (Fin p) ℝ)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Z, Matrix.mul_apply]
  have hne : (Zᵀ * Z).det ≠ 0 := by
    intro h0
    have h1 := hev (fun k => if ((e.symm k).1 : ℕ) = (e.symm k).2 then 1 else 0)
    rw [h0, map_zero] at h1
    have h2 : ((Matrix.of fun i j => (if ((e.symm (e (i, j))).1 : ℕ) = (e.symm (e (i, j))).2
        then (1:ℝ) else 0))ᵀ * (Matrix.of fun i j => (if ((e.symm (e (i, j))).1 : ℕ) =
        (e.symm (e (i, j))).2 then (1:ℝ) else 0) : Matrix (Fin n) (Fin p) ℝ)) = 1 := by
      ext a b
      simp only [Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.castLE hpn a)]
      · simp [Matrix.one_apply, Fin.ext_iff]
      · intro i _ hi
        have : (i : ℕ) ≠ a := fun h => hi (Fin.ext h)
        simp [this]
      · simp
    rw [h2] at h1
    simp at h1
  have hI' := hI.precomp e.symm.injective
  have hm : ∀ k, AEMeasurable (fun ω => X ω (e.symm k).1 (e.symm k).2) P :=
    fun k => (hL _ _).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hI'
  simp only [fun k => (hL (e.symm k).1 (e.symm k).2).map_eq] at hmap
  have h3 := ae_ne _ _ hne
  rw [← hmap] at h3
  have h4 := ae_of_ae_map (aemeasurable_pi_lambda _ hm) h3
  filter_upwards [h4] with ω hω
  rw [hev] at hω
  convert hω using 4 <;> ext i j <;> simp

/-- For a positive definite `W`, the norm of `W⁻¹` is at least `1 / W a a`; tangent-line form. -/
private lemma norm_inv_ge {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosDef) (a : Fin p) (c : ℝ) :
    2 * c - c ^ 2 * W a a ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖ := by
  have h1 := hW.inv.posSemidef.dotProduct_mulVec_nonneg (c • (W *ᵥ Pi.single a 1) - Pi.single a 1)
  have hdet : IsUnit W.det := hW.det_pos.ne'.isUnit
  have hsym : Wᵀ = W := by simpa using hW.isHermitian.eq
  have h2 : W⁻¹ *ᵥ (c • (W *ᵥ Pi.single a 1) - Pi.single a 1)
      = c • Pi.single a 1 - W⁻¹ *ᵥ Pi.single a 1 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have h3 : (W *ᵥ Pi.single a 1) ⬝ᵥ (W⁻¹ *ᵥ Pi.single a 1) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hsym,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
    simp
  rw [h2] at h1
  simp only [star_trivial, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h3] at h1
  simp at h1
  have h4 : W⁻¹ a a ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖ := by
    have h5 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹)
      (EuclideanSpace.single a 1)
    have h6 := PiLp.norm_apply_le ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹)
      (EuclideanSpace.single a 1)) a
    have h7 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ (EuclideanSpace.single a 1)) a
        = W⁻¹ a a := by
      have := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) W⁻¹ (EuclideanSpace.single a 1)) a
      rw [this]; simp
    rw [h7] at h6
    simp at h5
    exact (le_abs_self _).trans (h6.trans h5)
  nlinarith

end WishartLower

open MeasureTheory ProbabilityTheory Matrix WishartLower in
theorem OMA.solution : type_of% @OMA.S_mo_86356_c2.main := by
  intro n p hp hpn Ω _ P _ X hI hL
  have hpos : ∀ᵐ ω ∂P, ((X ω)ᵀ * X ω).PosDef := by
    filter_upwards [ae_det hpn P X hI hL] with ω hω
    have h := Matrix.posSemidef_conjTranspose_mul_self (X ω)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hω.isUnit)
  refine ⟨hpos, ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp hpn)
  let a : Fin p := ⟨0, hp⟩
  have hsq : ∀ i, Integrable (fun ω => X ω i a ^ 2) P ∧ ∫ ω, X ω i a ^ 2 ∂P = 1 := by
    intro i
    have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := by
      exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 2
    have hmem' : MemLp (fun ω => X ω i a) 2 P := by
      have := hmem
      rw [← (hL i a).map_eq] at this
      exact this.comp_of_map (hL i a).aemeasurable
    refine ⟨hmem'.integrable_sq, ?_⟩
    have hv := (hL i a).variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero (hL i a).aemeasurable
      (by rw [(hL i a).integral_eq, integral_id_gaussianReal])] at hv
    simpa using hv
  have hdiag : ∀ ω, ((X ω)ᵀ * X ω) a a = ∑ i, X ω i a ^ 2 := by
    intro ω; simp [Matrix.mul_apply, pow_two]
  have hint : Integrable (fun ω => (1 / (n:ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a) P := by
    simp only [hdiag]
    exact (integrable_finsetSum _ fun i _ => (hsq i).1).const_mul _
  have hval : ∫ ω, (1 / (n:ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a ∂P = (1 / n : ℝ) := by
    simp only [hdiag]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hsq i).1]
    simp only [(hsq _).2]
    simp; field_simp
  have hW0 : ∀ ω, 0 ≤ (1 / (n:ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a := by
    intro ω; rw [hdiag]; positivity
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (2 * (1 / (n:ℝ))) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω)ᵀ * X ω)⁻¹‖ₑ +
        ENNReal.ofReal ((1 / (n:ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a) := by
    filter_upwards [hpos] with ω hω
    rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (hW0 ω)]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_inv_ge _ hω a (1 / (n:ℝ))])
  have h := lintegral_mono_ae hpt
  rw [lintegral_add_right' _ hint.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hW0), hval] at h
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have h' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  have e : (1 / n : ENNReal) = ENNReal.ofReal (1 / (n:ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hn]; simp
  rw [e]; exact h'
