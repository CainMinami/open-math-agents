import OMAStatements.S_mo_307574_c2

section

open scoped RealInnerProductSpace
open OMA.S_mo_307574_c2

namespace PolynomialPOD

noncomputable section
variable {n k s p : ℕ}

private def energy (A : Fin s → Col n) (v : Col n) : ℝ :=
  ∑ j, ⟪v, A j⟫ ^ 2

private lemma energy_eq (A : Fin s → Col n) (u : Col n) :
    energy A u = ⟪u, scatter A u⟫ := by
  simp only [energy, scatter, inner_sum, real_inner_smul_right, real_inner_comm u, sq]

private lemma leading_exists (h : k ≤ n) (A : Fin s → Col n) :
    ∃ U : Fin k → Col n, Leading A U := by
  let T : Col n →ₗ[ℝ] Col n := ∑ j, (InnerProductSpace.rankOne ℝ (A j) (A j)).toLinearMap
  have hT : T.IsPositive := LinearMap.isPositive_sum _ fun j _ =>
    (InnerProductSpace.isPositive_rankOne_self (A j)).toLinearMap
  have hn : Module.finrank ℝ (Col n) = n := finrank_euclideanSpace_fin
  exact ⟨_, h, hT.1.eigenvectorBasis hn, _, hT.1.eigenvalues_antitone hn,
    hT.nonneg_eigenvalues hn, fun i =>
      (LinearMap.sum_apply _ _ _).symm.trans (hT.1.apply_eigenvectorBasis hn i), rfl⟩

private lemma leading_orth {A : Fin s → Col n} {U : Fin k → Col n}
    (hu : Leading A U) : Orthonormal ℝ U := by
  obtain ⟨h, b, _, _, _, _, rfl⟩ := hu
  exact b.orthonormal.comp _ (Fin.castLE_injective h)

/- 以第 k+1 个权重为阈值。每个方向的贡献最多取满一份，所有份额之和为 k。 -/
private lemma top_bound (h : k < n) (w z : Fin n → ℝ) (hw : Antitone w)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1) (hs : ∑ i, z i = k) :
    ∑ i, w i * z i ≤ ∑ i : Fin k, w (Fin.castLE h.le i) := by
  let r := w ⟨k, h⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have key : ∑ i, (w i - r) * z i ≤ ∑ i : Fin k, (w (Fin.castLE h.le i) - r) := by
    rw [Fin.sum_univ_add, ← add_zero (∑ i : Fin k, (w (Fin.castLE h.le i) - r))]
    exact add_le_add
      (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sub_nonneg.2 (hw i.isLt.le)) (hz' _))
      (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hw (Nat.le_add_right k i : (⟨k, h⟩ : Fin (k + m)) ≤ Fin.natAdd k i))) (hz _))
  simp [sub_mul, ← Finset.mul_sum, hs] at key
  linarith

private lemma captured (A : Fin s → Col n) (b : OrthonormalBasis (Fin n) ℝ (Col n))
    (w : Fin n → ℝ) (ev : ∀ i, scatter A (b i) = w i • b i)
    (v : Col n) : energy A v = ∑ i, w i * ⟪v, b i⟫ ^ 2 := by
  rw [energy_eq, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ⟪b i, scatter A v⟫ = ⟪scatter A (b i), v⟫ := by
    simp only [scatter, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (b i), mul_comm]
  rw [h, ev, real_inner_smul_left, real_inner_comm v (b i)]
  ring

private lemma energy_bound (h : k < n) {A : Fin s → Col n} {U V : Fin k → Col n}
    (hu : Leading A U) (hv : Orthonormal ℝ V) :
    ∑ l, energy A (V l) ≤ ∑ l, energy A (U l) := by
  obtain ⟨_, b, w, hw, _, ev, rfl⟩ := hu
  have hz' : ∀ i, ∑ l, ⟪V l, b i⟫ ^ 2 ≤ 1 := fun i => by
    simpa [b.norm_eq_one] using hv.sum_inner_products_le (s := Finset.univ) (b i)
  have hs : ∑ i, ∑ l, ⟪V l, b i⟫ ^ 2 = k := by
    rw [Finset.sum_comm]
    simp [b.sum_sq_inner_left, hv.norm_eq_one]
  calc
    _ = ∑ i, w i * ∑ l, ⟪V l, b i⟫ ^ 2 := by
      simp only [captured A b w ev, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := top_bound h w _ hw (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hz' hs
    _ = _ := Finset.sum_congr rfl fun l _ => by
      rw [energy_eq, ev, real_inner_smul_right, b.inner_eq_one, mul_one]

private lemma linear_loss {V : Fin k → Col n} (hv : Orthonormal ℝ V)
    (A : Fin s → Col n) (Y : Fin s → Code k) :
    loss A (linear V ∘ Y) = (∑ j, ‖A j‖ ^ 2) - (∑ l, energy A (V l)) +
      ∑ j, ∑ l, (Y j l - encode V (A j) l) ^ 2 := by
  unfold energy
  rw [Finset.sum_comm (f := fun l j => ⟪V l, A j⟫ ^ 2),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ‖linear V (Y j)‖ ^ 2 = ∑ l, Y j l ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [linear, sum_inner, real_inner_smul_left, hv.inner_right_fintype, sq]
  have h' : ⟪A j, linear V (Y j)⟫ = ∑ l, Y j l * ⟪V l, A j⟫ := by
    simp only [linear, inner_sum, real_inner_smul_right, real_inner_comm (A j)]
  simp only [Function.comp_apply, norm_sub_sq_real, encode, h, h', sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private lemma best_linear (h : k < n) {A : Fin s → Col n} {U : Fin k → Col n}
    (hu : Leading A U) (V : Fin k → Col n) (Y : Fin s → Code k) (hv : Orthonormal ℝ V) :
    loss A (linear U ∘ (encode U ∘ A)) ≤ loss A (linear V ∘ Y) := by
  rw [linear_loss (leading_orth hu), linear_loss hv]
  simp only [Function.comp_apply, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  exact le_add_of_le_of_nonneg (sub_le_sub_left (energy_bound h hu hv) _) (by positivity)


/- 从样本空间中的 s 个核列得到解，允许列向量线性相关。 -/
private lemma solve_exists (p : ℕ) (X : Fin s → Code k) : ∃ C, Solve p X C := by
  let v : Fin s → Col s := fun i => WithLp.toLp 2 fun l => kernel p (X i) (X l)
  let S := Submodule.span ℝ (Set.range v)
  have h : ∀ j, ∃ c : Fin s → ℝ,
      ∑ i, c i • v i = S.starProjection (EuclideanSpace.single j 1) :=
    fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (S.starProjection_apply_mem _)
  choose C hc using h
  refine ⟨C, fun j i => ?_⟩
  have orth := S.starProjection_inner_eq_zero (EuclideanSpace.single j 1) (v i)
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hc, PiLp.inner_apply] at orth
  simpa [v, weight] using orth

private lemma kernel_expand (p : ℕ) (x y : Code k) :
    kernel p x y = ∑ t : Term k p, feature t x * feature t y := by
  simp only [kernel, Fintype.sum_sigma, Fintype.sum_pow, feature, Finset.prod_mul_distrib]

private lemma tensor_eval (X : Fin s → Code k) (R : Fin s → Col n)
    (C : Fin s → Fin s → ℝ) (U : Fin k → Col n) (x : Code k) :
    decode U (tensor p X R C) x = linear U x + ∑ j, weight p X C j x • R j := by
  simp only [decode, tensor, weight, kernel_expand, Finset.smul_sum, smul_smul, Finset.mul_sum,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

private lemma recover (A : Fin s → Col n) {U : Fin k → Col n} (hu : Orthonormal ℝ U)
    (C : Fin s → Fin s → ℝ) (x : Code k) :
    let X := encode U ∘ A
    let R := A - linear U ∘ X
    encode U (decode U (tensor p X R C) x) = x := by
  intro X R
  have hr : ∀ i j, ⟪U i, R j⟫ = 0 := fun i j => by
    simp [R, X, inner_sub_right, linear, hu.inner_right_fintype, encode]
  funext i
  rw [tensor_eval, encode, inner_add_right, linear, hu.inner_right_fintype]
  simp [inner_sum, real_inner_smul_right, hr]

/- 核列与误差正交推出每个单项式与误差正交。这里利用特征矩的平方和。 -/
private lemma kernel_normal (X : Fin s → Code k) (r : Fin s → ℝ)
    (h : ∀ i, ∑ l, kernel p (X i) (X l) * r l = 0) (t : Term k p) :
    ∑ l, feature t (X l) * r l = 0 := by
  let M := Matrix.of fun (u : Term k p) l => feature u (X l)
  have := (Matrix.conjTranspose_mul_self_mulVec_eq_zero M r).1 (funext fun i => by
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, M, kernel_expand] using h i)
  exact congrFun this t

private lemma normal {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C)
    (R : Fin s → Col n) (t : Term k p) :
    ∑ l, feature t (X l) • (R l - ∑ j, weight p X C j (X l) • R j) = 0 := by
  have he : ∀ j, ∑ l, feature t (X l) * weight p X C j (X l) = feature t (X j) := fun j => by
    have h := kernel_normal X _ (hc j) t
    simp [mul_sub, sub_eq_zero] at h
    exact h.symm
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [sub_eq_zero, Finset.sum_comm]
  simp only [← Finset.sum_smul, he]


private lemma loss_nonneg (A B : Fin s → Col n) : 0 ≤ loss A B :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma optimal {A : Fin s → Col n} {U : Fin k → Col n} {X : Fin s → Code k}
    {W : Term k p → Col n}
    (h : ∀ t : Term k p, ∑ j, feature t (X j) • (A j - decode U W (X j)) = 0)
    (B : Term k p → Col n) :
    loss A (decode U B ∘ X) = loss A (decode U W ∘ X) +
      loss (decode U B ∘ X) (decode U W ∘ X) := by
  have diff : ∀ x, decode U B x - decode U W x = ∑ t, feature t x • (B t - W t) := fun x => by
    simp only [decode, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
  have cross : ∑ j, ⟪A j - decode U W (X j), decode U B (X j) - decode U W (X j)⟫ = 0 := by
    simp only [diff, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
      congrArg (fun v => ⟪v, B t - W t⟫) (h t)
  have e := fun j => norm_sub_sq_real (A j - decode U W (X j)) (decode U B (X j) - decode U W (X j))
  simp only [sub_sub_sub_cancel_right] at e
  simp only [loss, Function.comp_apply, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, cross, mul_zero, sub_zero]

private lemma fitted_normal (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C) :
    ∀ t : Term k p, ∑ j, feature t (X j) •
      (A j - decode U (tensor p X (A - linear U ∘ X) C) (X j)) = 0 := by
  intro t
  simp only [tensor_eval, sub_add_eq_sub_sub]
  exact normal hc (A - linear U ∘ X) t

private lemma optimal_fit (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C)
    (B : Term k p → Col n) :
    loss A (decode U (tensor p X (A - linear U ∘ X) C) ∘ X) ≤
      loss A (decode U B ∘ X) := by
  rw [optimal (fitted_normal A U hc) B]
  exact le_add_of_nonneg_right (loss_nonneg _ _)

private lemma fit_gain (A : Fin s → Col n) (U : Fin k → Col n)
    {X : Fin s → Code k} {C : Fin s → Fin s → ℝ} (hc : Solve p X C) :
    let L := linear U ∘ X
    let R := A - L
    let D := decode U (tensor p X R C)
    loss A L = loss A (D ∘ X) + loss L (D ∘ X) ∧
    (loss A (D ∘ X) < loss A L ↔ ∃ t : Term k p, ∑ j, feature t (X j) • R j ≠ 0) := by
  intro L R D
  have decode_zero : decode U (0 : Term k p → Col n) = linear U := by
    funext x
    simp [decode]
  have he : loss A L = loss A (D ∘ X) + loss L (D ∘ X) := by
    simpa only [decode_zero] using optimal (fitted_normal A U hc) 0
  refine ⟨he, fun hlt => ?_, fun ⟨t, ht⟩ => ?_⟩
  · by_contra! hz
    have he' := optimal (A := A) (U := U) (X := X) (W := (0 : Term k p → Col n))
      (by rw [decode_zero]; exact hz) (tensor p X R C)
    rw [decode_zero] at he'
    exact hlt.not_ge (he'.symm ▸ le_add_of_nonneg_right (loss_nonneg _ _))
  · by_contra! hle
    have h0 : loss L (D ∘ X) = 0 := by linarith [loss_nonneg L (D ∘ X)]
    have hLD : L = D ∘ X := funext fun j => by
      simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 j
        (Finset.mem_univ _)
    apply ht
    change ∑ j, feature t (X j) • (A j - L j) = 0
    rw [hLD]
    exact fitted_normal A U hc t

private def quadratic (hp : 2 ≤ p) (a b : Fin k) : Term k p :=
  ⟨⟨0, by omega⟩, ![a, b]⟩

private lemma quadratic_eval (hp : 2 ≤ p) (a b : Fin k) (x : Code k) :
    feature (quadratic hp a b) x = x a * x b :=
  Fin.prod_univ_two _


private def axis : Fin 1 → Col 2 := fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 0

private lemma parabola_leading : Leading parabola axis := by
  refine ⟨by decide, EuclideanSpace.basisFun (Fin 2) ℝ, ![8, 2],
    Fin.antitone_iff_succ_le.2 (by norm_num), by norm_num [Fin.forall_fin_two], fun i => ?_, ?_⟩
  · simp only [scatter, EuclideanSpace.inner_basisFun_real, Fin.sum_univ_two]
    ext l
    fin_cases i <;> fin_cases l <;> norm_num [parabola]
  · funext i
    fin_cases i
    rfl

private lemma parabola_result (hp : 2 ≤ p) :
    let X := encode axis ∘ parabola
    let R := parabola - linear axis ∘ X
    (∀ C, Solve p X C → loss parabola (decode axis (tensor p X R C) ∘ X) = 0) ∧
    ∀ (V : Fin 1 → Col 2) (Y : Fin 2 → Code 1), Orthonormal ℝ V →
      0 < loss parabola (linear V ∘ Y) := by
  intro X R
  let v := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hr : ∀ j, parabola j - linear axis (X j) = v := fun j => by
    ext l
    fin_cases j <;> fin_cases l <;>
      norm_num [linear, X, encode, axis, parabola, v, EuclideanSpace.inner_single_left]
  have hq : ∀ j, X j 0 * X j 0 = 4 := by
    norm_num [Fin.forall_fin_two, X, encode, axis, parabola, EuclideanSpace.inner_single_left]
  refine ⟨fun C hc => ?_, fun V Y hv => ?_⟩
  · let B : Term 1 p → Col 2 := fun t => if t = quadratic hp 0 0 then (1 / 4 : ℝ) • v else 0
    have hb : decode axis B ∘ X = parabola := by
      funext j
      simp [decode, B, quadratic_eval, hq, smul_smul, ← hr j]
    exact le_antisymm ((optimal_fit parabola axis hc B).trans_eq (by rw [hb]; simp [loss]))
      (loss_nonneg _ _)
  · apply lt_of_lt_of_le _ (best_linear (by decide) parabola_leading V Y hv)
    change 0 < ∑ j, ‖parabola j - linear axis (X j)‖ ^ 2
    norm_num [hr, v]

end
end PolynomialPOD

open PolynomialPOD

theorem OMA.solution : type_of% @OMA.S_mo_307574_c2.main := by
  constructor
  · intro n k s p h hp A
    refine ⟨leading_exists h.le A, ?_⟩
    intro U hu X L R
    have hlin := best_linear h hu
    refine ⟨hlin, solve_exists p X, ?_⟩
    intro C hc W D
    have horth := leading_orth hu
    obtain ⟨g1, g2⟩ := fit_gain A U hc
    have hle : loss A (D ∘ X) ≤ loss A L :=
      (le_add_of_nonneg_right (loss_nonneg _ _)).trans_eq g1.symm
    refine ⟨tensor_eval X R C U, recover A horth C, optimal_fit A U hc,
      fun V Y hv => hle.trans (hlin V Y hv),
      ⟨fun hlt => g2.1 (hlt U X horth),
        fun hm V Y hv => (g2.2 hm).trans_le (hlin V Y hv)⟩,
      fun a b hab => g2.2 ⟨quadratic hp a b, by simpa only [quadratic_eval] using hab⟩⟩
  · intro p hp
    exact ⟨axis, parabola_leading, parabola_result hp⟩

end
