import OMAStatements.S_mo_364052_c2

open MeasureTheory Matrix Module Submodule OMA.S_mo_364052_c2
open scoped RealInnerProductSpace

noncomputable section
namespace SOIntegral

variable {n m r : ℕ}

/- 张量幂在字基下的矩阵。 -/
def tensor (m : ℕ) (A : Matrix (Idx n) (Idx n) ℝ) : Matrix (Word n m) (Word n m) ℝ :=
  of fun i j => ∏ t, A (i t) (j t)

lemma tensor_mul (A D : Matrix (Idx n) (Idx n) ℝ) :
    tensor m (A * D) = tensor m A * tensor m D := by
  ext i j
  simp only [tensor, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun t a => A (i t) a * D a (j t))]
  simp only [Finset.prod_mul_distrib]

lemma tensor_one : tensor m (1 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (one_apply_ne ht)

abbrev E (n : ℕ) := EuclideanSpace ℝ (Idx n)
abbrev Iso (n : ℕ) := E n ≃ₗᵢ[ℝ] E n
abbrev std (n : ℕ) := EuclideanSpace.basisFun (Idx n) ℝ

def mat (f : Iso n) := LinearMap.toMatrix (std n).toBasis (std n).toBasis f.toLinearMap

lemma mat_mul (f g : Iso n) : mat (f * g) = mat f * mat g :=
  LinearMap.toMatrix_mul _ f.toLinearMap g.toLinearMap

lemma mat_one : mat (1 : Iso n) = 1 :=
  LinearMap.toMatrix_id _

lemma mat_orth (f : Iso n) : mat f ∈ Matrix.orthogonalGroup (Idx n) ℝ :=
  f.toMatrix_mem_unitaryGroup (std n) (std n)

lemma mat_surj (U : SO n) : ∃ f : Iso n, mat f = U.val := by
  have hA : U.valᴴ * U.val = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp U.prop).1
  have hp : ∀ x y : E n, ⟪U.val.toEuclideanLin x, U.val.toEuclideanLin y⟫ =
      ⟪x, y⟫ := by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, ((toLin (std n).toBasis (std n).toBasis U.valᴴ).comp
      (toLin (std n).toBasis (std n).toBasis U.val)) y⟫ = _
    rw [← Matrix.toLin_mul, hA, Matrix.toLin_one, LinearMap.id_apply]
  refine ⟨(U.val.toEuclideanLin.isometryOfInner hp).toLinearIsometryEquiv rfl, ?_⟩
  exact LinearMap.toMatrix_toLin (std n).toBasis (std n).toBasis U.val

def reflM (x : E n) : Iso n := reflection (ℝ ∙ x)ᗮ

lemma refl_det {x : E n} (hx : x ≠ 0) : (mat (reflM x)).det = -1 := by
  unfold mat reflM
  rw [LinearMap.det_toMatrix, Submodule.det_reflection, orthogonal_orthogonal,
    finrank_span_singleton hx, pow_one]

lemma refl_sq (x : E n) : reflM x * reflM x = 1 := reflection_mul_reflection _

lemma refl_zero : reflM (0 : E n) = 1 := by
  ext x : 1
  change reflection (ℝ ∙ (0 : E n))ᗮ x = x
  apply reflection_mem_subspace_eq_self
  simp

lemma refl_entry (x : E n) (i j : Idx n) :
    ‖x‖ ^ 2 * mat (reflM x) i j =
      (if i = j then ‖x‖ ^ 2 else 0) - 2 * x i * x j := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
  change ‖x‖ ^ 2 * (reflM x (std n j)) i = _
  rw [reflM, reflection_orthogonal_apply, reflection_singleton_apply,
    EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  split <;> field_simp <;> ring

open MvPolynomial

lemma eval_q (x : E n) : eval (fun a => x a) (q n) = ‖x‖ ^ 2 := by
  simp [q, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma eval_row (x : E n) (v : Word n m → ℝ) (i : Word n m) :
    eval (fun a => x a) (rowPoly v i) =
      (‖x‖ ^ 2) ^ m * (tensor m (mat (reflM x)) *ᵥ v) i := by
  simp only [rowPoly, map_sum, map_mul, map_prod, map_sub, map_ofNat, eval_X, eval_C,
    apply_ite (eval (fun a => x a)), map_zero, eval_q, ← refl_entry, tensor, mulVec,
    dotProduct, of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  simp only [Finset.mul_sum, mul_assoc]

def pole (n : ℕ) : E n := EuclideanSpace.single 0 1

lemma pole_norm : ‖pole n‖ = 1 := by simp [pole]
lemma pole_ne : pole n ≠ 0 := norm_ne_zero_iff.mp (by rw [pole_norm]; norm_num)

def action (m : ℕ) (x : E n) := tensor m (mat (reflM x))

lemma action_sq (x : E n) (v : Word n m → ℝ) :
    action m x *ᵥ action m x *ᵥ v = v := by
  rw [mulVec_mulVec, action, ← tensor_mul, ← mat_mul, refl_sq, mat_one, tensor_one, one_mulVec]

lemma equations_iff (v : Word n m → ℝ) :
    equations v ↔ ∀ x : E n, x ≠ 0 → action m x *ᵥ v = action m (pole n) *ᵥ v := by
  have he (i : Word n m) : eval (fun a => if a = 0 then 1 else 0) (rowPoly v i) =
      (action m (pole n) *ᵥ v) i := by
    simpa only [pole_norm, one_pow, one_mul, action, show (fun a => pole n a) =
      (fun a => if a = 0 then 1 else 0) by funext a; simp [pole, EuclideanSpace.single, PiLp.single_apply]]
      using eval_row (pole n) v i
  constructor
  · intro h x hx
    funext i
    have hi := congrArg (eval (fun a => x a)) (h i)
    rw [eval_row, map_mul, map_pow, eval_q, eval_C, he] at hi
    exact mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))) hi
  · intro h i
    apply MvPolynomial.funext
    intro y
    let x : E n := WithLp.toLp 2 y
    change eval (fun a => x a) _ = eval (fun a => x a) _
    rw [eval_row, map_mul, map_pow, eval_q, eval_C, he]
    change (‖x‖ ^ 2) ^ m * (action m x *ᵥ v) i = _
    by_cases hx : x = 0
    · cases m with
      | zero => simp [action, tensor, mulVec, dotProduct]
      | succ k => simp [hx]
    · rw [h x hx]

/- 反射词的两个可能状态由行列式区分。零法向量对应恒等映射。 -/
lemma parity (v : Word n m → ℝ)
    (h : ∀ x : E n, x ≠ 0 → action m x *ᵥ v = action m (pole n) *ᵥ v)
    (l : List (E n)) :
    let A := mat (l.map reflM).prod
    (A.det = 1 ∧ tensor m A *ᵥ v = v) ∨
    (A.det = -1 ∧ tensor m A *ᵥ v = action m (pole n) *ᵥ v) := by
  induction l with
  | nil => simp [mat_one, tensor_one]
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, mat_mul]
    by_cases hx : x = 0
    · simpa only [hx, refl_zero, mat_one, Matrix.one_mul] using ih
    rw [det_mul, refl_det hx, tensor_mul, ← mulVec_mulVec]
    rcases ih with ⟨hd, hv⟩ | ⟨hd, hv⟩
    · right
      rw [hd, hv, mul_one]
      exact ⟨rfl, h x hx⟩
    · left
      rw [hd, hv, ← h x hx, neg_mul_neg, one_mul]
      exact ⟨rfl, action_sq x v⟩

lemma fixed_iff (v : Word n m → ℝ) :
    equations v ↔ ∀ U : SO n, tensor m U.val *ᵥ v = v := by
  rw [equations_iff]
  constructor
  · intro h U
    obtain ⟨f, hf⟩ := mat_surj U
    obtain ⟨l, _, hl⟩ := f.reflections_generate_dim
    have he : mat (l.map reflM).prod = U.val := by
      rw [← hf, hl]; rfl
    have H := parity v h l
    dsimp only at H
    rw [he, (mem_specialOrthogonalGroup_iff.mp U.prop).2] at H
    rcases H with h1 | h2
    · exact h1.2
    · norm_num at h2
  · intro h x hx
    let f := reflM x * reflM (pole n)
    have hf : mat f ∈ Matrix.specialOrthogonalGroup (Idx n) ℝ := by
      refine mem_specialOrthogonalGroup_iff.mpr ⟨mat_orth _, ?_⟩
      rw [show mat f = _ from mat_mul _ _, det_mul, refl_det hx, refl_det pole_ne]
      norm_num
    have H := h ⟨mat f, hf⟩
    change tensor m (mat (reflM x * reflM (pole n))) *ᵥ v = v at H
    rw [mat_mul, tensor_mul, ← mulVec_mulVec] at H
    change action m x *ᵥ action m (pole n) *ᵥ v = v at H
    exact (congrArg (action m x *ᵥ ·) H).symm.trans (action_sq x _)

def fixed (n m : ℕ) : Submodule ℝ (Word n m → ℝ) where
  carrier := {v | ∀ U : SO n, tensor m U.val *ᵥ v = v}
  add_mem' := by
    intro v w hv hw U
    rw [mulVec_add, hv U, hw U]
  zero_mem' := by intro U; exact mulVec_zero _
  smul_mem' := by
    intro c v hv U
    rw [mulVec_smul, hv U]

lemma basis_exists (n m : ℕ) :
    ∃ (r : ℕ) (B : Matrix (Word n m) (Fin r) ℝ), solutionBasis B := by
  let K := fixed n m
  let e := (Module.finBasis ℝ K).equivFun.symm
  let f := K.subtype.comp e.toLinearMap
  refine ⟨_, LinearMap.toMatrix' f, ?_, ?_⟩
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact e.injective (Subtype.ext h)
  · intro v
    rw [fixed_iff]
    change v ∈ K ↔ _
    simp only [LinearMap.toMatrix'_mulVec]
    constructor
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      change (e (e.symm ⟨v, hv⟩)).val = v
      rw [e.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      exact (e c).property

lemma gram_ne {B : Matrix (Word n m) (Fin r) ℝ} (hB : solutionBasis B) :
    (Bᵀ * B).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul_self_mulVec_eq_zero] at hz
  exact hv (hB.1 (hz.trans (mulVec_zero B).symm))

/- 逐列积分。只使用 Haar 概率测度的左不变性。 -/
variable (μ : Measure (SO n)) [IsProbabilityMeasure μ]

lemma entry_bound (U : SO n) (a b : Idx n) : ‖U.val a b‖ ≤ 1 := by
  obtain ⟨f, hf⟩ := mat_surj U
  rw [← hf, mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis]
  change ‖(f (std n b)) a‖ ≤ 1
  exact (PiLp.norm_apply_le _ _).trans (by rw [f.norm_map, OrthonormalBasis.norm_eq_one])

lemma integrable_entry (i j : Word n m) :
    Integrable (fun U : SO n => tensor m U.val i j) μ := by
  have hc : Continuous (fun U : SO n => tensor m U.val i j) := by
    simp only [tensor, of_apply]
    exact continuous_finsetProd _ fun t _ =>
      (continuous_subtype_val : Continuous (fun U : SO n => U.val)).matrix_elem (i t) (j t)
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun U => ?_
  rw [tensor, of_apply, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => entry_bound U _ _)

def avg (j : Word n m) : Word n m → ℝ :=
  fun i => ∫ U : SO n, tensor m U.val i j ∂μ

lemma dot_avg (u : Word n m → ℝ) (j : Word n m) :
    u ⬝ᵥ avg μ j = ∫ U : SO n, u ⬝ᵥ (tensor m U.val).col j ∂μ := by
  simp only [dotProduct, avg, Matrix.col_apply]
  rw [integral_finsetSum _ (fun i _ => (integrable_entry μ i j).const_mul (u i))]
  simp only [integral_const_mul]

lemma avg_fixed [Measure.IsMulLeftInvariant μ] (j : Word n m) :
    equations (avg μ j) := by
  apply (fixed_iff _).mpr
  intro A
  funext i
  change (tensor m A.val i) ⬝ᵥ avg μ j = _
  rw [dot_avg]
  have he (U : SO n) : tensor m A.val i ⬝ᵥ (tensor m U.val).col j =
      tensor m (A * U).val i j := by
    change _ = tensor m (A.val * U.val) i j
    rw [tensor_mul]
    rfl
  simp_rw [he]
  exact integral_mul_left_eq_self (μ := μ) (fun U : SO n => tensor m U.val i j) A

lemma dot_fixed (u : Word n m → ℝ) (hu : equations u) (j : Word n m) :
    u ⬝ᵥ avg μ j = u j := by
  rw [dot_avg]
  have he (U : SO n) : u ⬝ᵥ (tensor m U.val).col j = u j := by
    have hU : U.valᵀ ∈ Matrix.specialOrthogonalGroup (Idx n) ℝ := by
      obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp U.prop
      rw [mem_specialOrthogonalGroup_iff, det_transpose, mem_orthogonalGroup_iff,
        transpose_transpose]
      exact ⟨(mem_orthogonalGroup_iff' _ _).mp ho, hd⟩
    have h := (fixed_iff _).mp hu ⟨U.valᵀ, hU⟩
    rw [dotProduct_comm]
    exact congrFun h j
  simp_rw [he]
  simp

lemma formula [Measure.IsMulLeftInvariant μ]
    {B : Matrix (Word n m) (Fin r) ℝ} (hB : solutionBasis B) (i j : Word n m) :
    avg μ j i = ∑ a : Fin r, ∑ b : Fin r, B i a * (Bᵀ * B)⁻¹ a b * B j b := by
  obtain ⟨c, hc⟩ := (hB.2 _).mp (avg_fixed μ j)
  have hd : Bᵀ *ᵥ avg μ j = B j := by
    funext a
    have ha : equations (B.col a) := (hB.2 _).mpr ⟨Pi.single a 1, mulVec_single_one B a⟩
    exact dot_fixed μ _ ha j
  rw [← hc, mulVec_mulVec] at hd
  have hc' : c = (Bᵀ * B)⁻¹ *ᵥ B j := by
    rw [← hd, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_ne hB)),
      one_mulVec]
  rw [← hc, hc']
  simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]

end SOIntegral

theorem OMA.solution : type_of% @OMA.S_mo_364052_c2.main := by
  intro n m
  refine ⟨SOIntegral.basis_exists n m, ?_⟩
  intro r B hB
  refine ⟨SOIntegral.gram_ne hB, ?_⟩
  intro μ _ _ i j
  exact SOIntegral.formula μ hB i j

end
