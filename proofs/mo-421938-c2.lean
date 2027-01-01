import OMAStatements.S_mo_421938_c2
import Mathlib

namespace P421938
open MeasureTheory Filter Topology InnerProductSpace OMA.S_mo_421938_c2
open scoped RealInnerProductSpace

/-- The real inner product as a bilinear map. -/
noncomputable def ipL (n : ℕ) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E n)).toContinuousLinearMap

lemma ipL_apply {n : ℕ} (x y : E n) : ipL n x y = ⟪x, y⟫ := rfl

lemma gauss_deriv {n : ℕ} (b x : E n) (c : ℝ) :
    HasFDerivAt (fun z : E n => Real.exp (c * ‖z - b‖ ^ 2))
      ((Real.exp (c * ‖x - b‖ ^ 2) * (2 * c)) • ipL n (x - b)) x := by
  have h1 : HasFDerivAt (fun z : E n => z - b) (ContinuousLinearMap.id ℝ (E n)) x :=
    (hasFDerivAt_id x).sub_const b
  have h2 := ((h1.norm_sq).const_mul c).exp
  refine h2.congr_fderiv ?_
  ext v
  simp [ipL_apply]
  ring

lemma gauss_deriv2 {n : ℕ} (b x : E n) (c : ℝ) :
    HasFDerivAt (fun z : E n => (Real.exp (c * ‖z - b‖ ^ 2) * (2 * c)) • ipL n (z - b))
      ((Real.exp (c * ‖x - b‖ ^ 2) * (2 * c)) • ipL n +
        ((2 * c) • ((Real.exp (c * ‖x - b‖ ^ 2) * (2 * c)) • ipL n (x - b))).smulRight
          (ipL n (x - b))) x := by
  have h1 : HasFDerivAt (fun z : E n => ipL n (z - b))
      (ipL n) x := by
    exact ((ipL n).hasFDerivAt (x := x - b)).comp x ((hasFDerivAt_id x).sub_const b)
  exact ((gauss_deriv b x c).mul_const (2 * c)).smul h1

lemma lap_sum {n : ℕ} {κ : Type*} [Fintype κ] (k : κ → ℝ) (b : κ → E n) (c : ℝ) (x : E n) :
    Laplacian.laplacian (fun z : E n => ∑ w, k w * Real.exp (c * ‖z - b w‖ ^ 2)) x =
      ∑ w, k w * (Real.exp (c * ‖x - b w‖ ^ 2) * (2 * c * n + 4 * c ^ 2 * ‖x - b w‖ ^ 2)) := by
  have h1 : fderiv ℝ (fun z : E n => ∑ w, k w * Real.exp (c * ‖z - b w‖ ^ 2)) =
      fun z => ∑ w, k w • ((Real.exp (c * ‖z - b w‖ ^ 2) * (2 * c)) • ipL n (z - b w)) := by
    funext z
    exact (HasFDerivAt.fun_sum fun w _ => (gauss_deriv (b w) z c).const_mul (k w)).fderiv
  have h2 : HasFDerivAt (fun z => ∑ w, k w • ((Real.exp (c * ‖z - b w‖ ^ 2) * (2 * c)) •
      ipL n (z - b w))) _ x := HasFDerivAt.fun_sum (u := Finset.univ)
    fun w _ => (gauss_deriv2 (b w) x c).const_smul (k w)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  rw [h1, h2.fderiv]
  simp only [sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h3 : ∑ i, ⟪x - b w, EuclideanSpace.basisFun (Fin n) ℝ i⟫ ^ 2 = ‖x - b w‖ ^ 2 := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_left (x - b w)
    simpa [real_inner_comm] using this
  have h4 : ∀ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i⟫ = (1 : ℝ) := by
    intro i
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, one_pow]
  have h5 : ∀ i, (k w • ((Real.exp (c * ‖x - b w‖ ^ 2) * (2 * c)) • ipL n +
        ((2 * c) • ((Real.exp (c * ‖x - b w‖ ^ 2) * (2 * c)) • ipL n (x - b w))).smulRight
          (ipL n (x - b w)))) (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i)
      = k w * Real.exp (c * ‖x - b w‖ ^ 2) * (2 * c) + k w * Real.exp (c * ‖x - b w‖ ^ 2) * (4 * c ^ 2) *
        ⟪x - b w, EuclideanSpace.basisFun (Fin n) ℝ i⟫ ^ 2 := by
    intro i
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ipL_apply, smul_eq_mul, h4]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, h3]
  simp
  ring

lemma time_deriv (n : ℕ) (r t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-r / (4 * s)))
      ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (Real.exp (-(1 / (4 * t)) * r) *
        (2 * (-(1 / (4 * t))) * n + 4 * (-(1 / (4 * t))) ^ 2 * r))) t := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h2 := h1.rpow_const (p := -(n : ℝ) / 2) (Or.inl hp.ne')
  have h3 : HasDerivAt (fun s : ℝ => -r / (4 * s)) (r / (4 * t ^ 2)) t := by
    have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    refine ((hasDerivAt_const t (-r)).div h4 (by positivity)).congr_deriv ?_
    field_simp
    ring
  refine (h2.mul h3.exp).congr_deriv ?_
  rw [Real.rpow_sub_one hp.ne']
  have e : -(1 / (4 * t)) * r = -r / (4 * t) := by ring
  rw [e]
  field_simp
  ring

lemma K_eq {n : ℕ} (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W] (ε : W →* ℤˣ) (y : E n) (t : ℝ) :
    (fun z => K W ε z y t) = fun z => ∑ w : W, ((((ε w : ℤˣ) : ℤ) : ℝ) *
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) *
        Real.exp (-(1 / (4 * t)) * ‖z - (w : E n ≃ₗᵢ[ℝ] E n) y‖ ^ 2) := by
  funext z
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : -(1 / (4 * t)) * ‖z - (w : E n ≃ₗᵢ[ℝ] E n) y‖ ^ 2 =
      -‖z - (w : E n ≃ₗᵢ[ℝ] E n) y‖ ^ 2 / (4 * t) := by ring
  rw [e]
  exact (mul_assoc _ _ _).symm

lemma heat {n : ℕ} (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W] (ε : W →* ℤˣ) (x y : E n) (t : ℝ)
    (ht : 0 < t) :
    HasDerivAt (fun s => K W ε x y s) (Laplacian.laplacian (fun z => K W ε z y t) x) t := by
  rw [K_eq, lap_sum]
  refine (HasDerivAt.fun_sum fun (w : W) _ =>
    (time_deriv n (‖x - (w : E n ≃ₗᵢ[ℝ] E n) y‖ ^ 2) t ht).const_mul
      (((ε w : ℤˣ) : ℤ) : ℝ)).congr_deriv ?_
  exact Finset.sum_congr rfl fun w _ => by ring

lemma equivariant {n : ℕ} (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W] (ε : W →* ℤˣ) (r : W)
    (x y : E n) (t : ℝ) :
    K W ε ((r : E n ≃ₗᵢ[ℝ] E n) x) y t = (((ε r : ℤˣ) : ℤ) : ℝ) * K W ε x y t := by
  unfold K
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft r)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ‖(r : E n ≃ₗᵢ[ℝ] E n) x - ((r * w : W) : E n ≃ₗᵢ[ℝ] E n) y‖ =
      ‖x - (w : E n ≃ₗᵢ[ℝ] E n) y‖ := by
    rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
  rw [Equiv.coe_mulLeft, h1, map_mul]
  push_cast
  ring

lemma refl_fix {n : ℕ} (v x : E n) (h : ⟪v, x⟫ = 0) : refl v x = x :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)

lemma refl_neg {n : ℕ} (v : E n) : refl v v = -v :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg v

lemma cone_open {n : ℕ} {ι : Type} [Finite ι] (α : ι → E n) : IsOpen (cone α) := by
  have : cone α = ⋂ i, {x | 0 < ⟪α i, x⟫} := by ext x; simp [cone]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)

lemma frontier_wall {n : ℕ} {ι : Type} [Finite ι] (α : ι → E n) (x : E n)
    (hx : x ∈ frontier (cone α)) : ∃ i, ⟪α i, x⟫ = 0 := by
  rw [(cone_open α).frontier_eq] at hx
  have h1 : ∀ i, 0 ≤ ⟪α i, x⟫ := fun i => by
    have hc : IsClosed {x : E n | 0 ≤ ⟪α i, x⟫} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal (fun z (hz : z ∈ cone α) => (hz i).le) hc hx.1
  by_contra hne
  push Not at hne
  exact hx.2 fun i => lt_of_le_of_ne (h1 i) (hne i).symm

lemma neumann {n : ℕ} (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W] (ε : W →* ℤˣ) (v x y : E n)
    (hv : refl v ∈ W) (h1 : ε ⟨refl v, hv⟩ = 1) (hx : ⟪v, x⟫ = 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => K W ε (x + s • v) y t) 0 0 := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => K W ε (x + s • v) y t) 0 := by
    have h2 : DifferentiableAt ℝ (fun z => K W ε z y t) (x + (0 : ℝ) • v) := by
      rw [K_eq]
      exact (HasFDerivAt.fun_sum fun w _ => (gauss_deriv _ _ _).const_mul _).differentiableAt
    have h3 : DifferentiableAt ℝ (fun s : ℝ => x + s • v) 0 :=
      (differentiableAt_id.smul_const v).const_add x
    exact DifferentiableAt.comp (g := fun z => K W ε z y t) (0 : ℝ) h2 h3
  have heven : (fun s : ℝ => K W ε (x + (-s) • v) y t) = fun s : ℝ => K W ε (x + s • v) y t := by
    funext s
    have h3 := equivariant W ε ⟨refl v, hv⟩ (x + s • v) y t
    rw [h1] at h3
    have h4 : refl v (x + s • v) = x + (-s) • v := by
      rw [map_add, map_smul, refl_fix v x hx, refl_neg, smul_neg, neg_smul]
    simp only [h4] at h3
    simpa using h3
  have h5 := deriv_comp_neg (fun s : ℝ => K W ε (x + s • v) y t) 0
  rw [heven, neg_zero] at h5
  have h6 : deriv (fun s : ℝ => K W ε (x + s • v) y t) 0 = 0 := by linarith
  have h7 := hd.hasDerivAt
  rwa [h6] at h7

/-- The Gaussian kernel is an approximate identity. -/
lemma approx {n : ℕ} (f : E n → ℝ) (hf : Integrable f) (x : E n) (hx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y, ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖x - y‖ ^ 2 / (4 * t))) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have h1 := Real.tendsto_integral_gaussian_smul' (f := fun y => (f y : ℂ)) hf.ofReal
    (Complex.continuous_ofReal.continuousAt.comp hx)
  have h2 : Tendsto (fun t : ℝ => (4 * Real.pi ^ 2)⁻¹ * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have h3 := (Complex.continuous_re.tendsto _).comp (h1.comp h2)
  rw [Complex.ofReal_re] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h4 : ∀ y, (((Real.pi : ℂ) * (((4 * Real.pi ^ 2)⁻¹ * t⁻¹ : ℝ) : ℂ)) ^
      ((Module.finrank ℝ (E n) : ℂ) / 2) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (((4 * Real.pi ^ 2)⁻¹ * t⁻¹ : ℝ) : ℂ) * (‖x - y‖ : ℂ) ^ 2)) •
      (f y : ℂ) = ((((4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖x - y‖ ^ 2 / (4 * t))) * f y : ℝ) : ℂ) := by
    intro y
    have e1 : (Real.pi : ℂ) * (((4 * Real.pi ^ 2)⁻¹ * t⁻¹ : ℝ) : ℂ) = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have e2 : ((Module.finrank ℝ (E n) : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by
      rw [finrank_euclideanSpace_fin]; push_cast; rfl
    have e3 : -(Real.pi : ℂ) ^ 2 * (((4 * Real.pi ^ 2)⁻¹ * t⁻¹ : ℝ) : ℂ) * (‖x - y‖ : ℂ) ^ 2 =
        ((-‖x - y‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
      have : -‖x - y‖ ^ 2 / (4 * t) = -Real.pi ^ 2 * ((4 * Real.pi ^ 2)⁻¹ * t⁻¹) * ‖x - y‖ ^ 2 := by
        field_simp
      rw [this]; push_cast; rfl
    rw [e1, e2, e3, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_div (2 : ℝ) (n : ℝ)]
  simp only [Function.comp_apply]
  rw [integral_congr_ae (ae_of_all _ h4), integral_complex_ofReal, Complex.ofReal_re]

lemma apply_inv {n : ℕ} (w : E n ≃ₗᵢ[ℝ] E n) (x : E n) : w (w⁻¹ x) = x := by
  rw [← Function.comp_apply (f := w), ← LinearIsometryEquiv.coe_mul, mul_inv_cancel]
  rfl

lemma initial {n : ℕ} {ι : Type} [Finite ι] (α : ι → E n) (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W]
    (ε : W →* ℤˣ) (hW : IsChamber α W) (f : E n → ℝ) (hf : IntegrableOn f (cone α)) (x : E n)
    (hx : x ∈ cone α) (hc : ContinuousAt f x) :
    Tendsto (fun t => ∫ y in cone α, K W ε x y t * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  classical
  have hΩ := cone_open α
  set g := (cone α).indicator f with hg
  have hgi : Integrable g := hf.integrable_indicator hΩ.measurableSet
  have hg1 : ∀ w : W, ContinuousAt g ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x) ∧
      g ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x) = if w = 1 then f x else 0 := by
    intro w
    by_cases h : w = 1
    · subst h
      have h1 : ((1 : W) : E n ≃ₗᵢ[ℝ] E n)⁻¹ x = x := by simp
      rw [h1, if_pos rfl]
      refine ⟨hc.congr ?_, Set.indicator_of_mem hx f⟩
      filter_upwards [hΩ.mem_nhds hx] with z hz
      exact (Set.indicator_of_mem hz f).symm
    · rw [if_neg h]
      have h1 : g =ᶠ[𝓝 ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x)] fun _ => 0 := by
        have h2 : (w : E n ≃ₗᵢ[ℝ] E n) ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x) = x := by
          exact apply_inv _ _
        have h3 : (w : E n ≃ₗᵢ[ℝ] E n) ⁻¹' cone α ∈ 𝓝 ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x) := by
          refine (w : E n ≃ₗᵢ[ℝ] E n).continuous.continuousAt.preimage_mem_nhds ?_
          rw [h2]; exact hΩ.mem_nhds hx
        filter_upwards [h3] with z hz
        refine Set.indicator_of_notMem (fun hz' => ?_) f
        exact hW.2 w w.2 (fun h' => h (Subtype.ext h')) z hz' hz
      exact ⟨continuousAt_const.congr h1.symm, h1.eq_of_nhds⟩
  have h2 : Tendsto (fun t : ℝ => ∑ w : W, (((ε w : ℤˣ) : ℤ) : ℝ) *
      ∫ y, ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖(w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x - y‖ ^ 2 / (4 * t))) * g y) (𝓝[>] 0)
      (𝓝 (∑ w : W, (((ε w : ℤˣ) : ℤ) : ℝ) * g ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x))) :=
    tendsto_finsetSum _ fun w _ => (approx g hgi _ (hg1 w).1).const_mul _
  have h3 : ∑ w : W, (((ε w : ℤˣ) : ℤ) : ℝ) * g ((w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x) = f x := by
    rw [Finset.sum_eq_single 1]
    · rw [(hg1 1).2]; simp
    · intro w _ hw
      rw [(hg1 w).2, if_neg hw, mul_zero]
    · simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hnorm : ∀ (w : W) y, ‖(w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x - y‖ = ‖x - (w : E n ≃ₗᵢ[ℝ] E n) y‖ := by
    intro w y
    rw [← (w : E n ≃ₗᵢ[ℝ] E n).norm_map, map_sub, apply_inv]
  rw [← integral_indicator hΩ.measurableSet]
  have h4 : ∀ y, (cone α).indicator (fun y => K W ε x y t * f y) y = ∑ w : W, (((ε w : ℤˣ) : ℤ) : ℝ) *
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖(w : E n ≃ₗᵢ[ℝ] E n)⁻¹ x - y‖ ^ 2 / (4 * t))) * g y) := by
    intro y
    have h5 : (cone α).indicator (fun y => K W ε x y t * f y) y = K W ε x y t * g y := by
      by_cases hy : y ∈ cone α
      · rw [Set.indicator_of_mem hy, hg, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hg, Set.indicator_of_notMem hy, mul_zero]
    rw [h5, K, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [hnorm]; ring
  simp_rw [h4]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro w _
    refine Integrable.const_mul ?_ _
    refine hgi.bdd_mul (c := (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      rw [neg_div]
      exact neg_nonpos.2 (by positivity)

end P421938

theorem OMA.solution : type_of% @OMA.S_mo_421938_c2.main := by
  intro n ι _ α W _ ε hW
  refine ⟨fun x y t ht => P421938.heat W ε x y t ht, fun h x hx y t => ?_,
    fun h i x hx y t _ => P421938.neumann W ε _ x y (hW.1 i) (h i) hx t,
    fun f hf x hx hc => P421938.initial α W ε hW f hf x hx hc⟩
  obtain ⟨i, hi⟩ := P421938.frontier_wall α x hx
  have h1 := P421938.equivariant W ε ⟨_, hW.1 i⟩ x y t
  rw [h i] at h1
  simp only [P421938.refl_fix _ x hi] at h1
  push_cast at h1
  linarith
