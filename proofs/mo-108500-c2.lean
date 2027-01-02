import OMAStatements.S_mo_108500_c2

open Matrix Finset
open scoped Matrix.Norms.Elementwise
namespace OMA.S_mo_108500_c2
noncomputable section
variable {n : ℕ}

/- 由 Carathéodory 定理，凸包是有限多个紧集的并。 -/
private theorem compactHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let K (m : ℕ) : Set E :=
    (fun t : (Fin m → ℝ) × (Fin m → E) => ∑ i, t.1 i • t.2 i) ''
      (stdSimplex ℝ (Fin m) ×ˢ {z : Fin m → E | ∀ i, z i ∈ s})
  have hc (m : ℕ) : IsCompact (K m) := by
    have hp : IsCompact {z : Fin m → E | ∀ i, z i ∈ s} :=
      isCompact_pi_infinite (s := fun _ : Fin m => s) (fun _ => hs)
    exact ((isCompact_stdSimplex ℝ (Fin m)).prod hp).image (by fun_prop)
  suffices he : convexHull ℝ s = ⋃ m ∈ range (Module.finrank ℝ E + 2), K m by
    rw [he]
    exact Finset.isCompact_biUnion _ (fun m _ => hc m)
  ext x
  simp only [Set.mem_iUnion, mem_range]
  constructor
  · intro hx
    obtain ⟨ι, inst, z, w, hz, hi, hw, hsum, hcombo⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin ι).symm
    have hb := hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    refine ⟨Fintype.card ι, by omega, (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩,
      fun i => hz ⟨e i, rfl⟩⟩, ?_⟩
    · exact (e.sum_comp w).trans hsum
    · exact (e.sum_comp (fun i => w i • z i)).trans hcombo
  · rintro ⟨m, _, ⟨w, z⟩, ⟨⟨hw, hw'⟩, hz⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype w z hw hw' hz rfl

private theorem rowBound {A B : Mat n} (h : A * Aᵀ + B * Bᵀ = 1) : ‖A‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have he := congrArg (fun M : Mat n => M i i) h
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, one_apply_eq] at he
  have ha := single_le_sum (f := fun k => A i k * A i k)
    (fun k _ => mul_self_nonneg _) (mem_univ j)
  have hb : 0 ≤ ∑ k, B i k * B i k := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

private theorem compactBalanced (n : ℕ) : IsCompact (balanced n) := by
  have hc : IsClosed (balanced n) := by
    unfold balanced
    rw [Set.ofPred_and]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_closedBall (0 : Pair n) 1).of_isClosed_subset hc
  intro X hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨rowBound hx.1, rowBound ((add_comm _ _).trans hx.1)⟩

private theorem circleMax (x y : ℝ) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a*x + b*y = √(x^2 + y^2) := by
  let r := √(x^2 + y^2)
  have hr : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨1, 0, by norm_num, by simp [hx, hy]⟩
  refine ⟨x/r, y/r, ?_, ?_⟩
  · field_simp
    nlinarith
  · change x/r*x + y/r*y = r
    field_simp
    nlinarith

private theorem circleLe {a b : ℝ} (h : a^2 + b^2 = 1) (x y : ℝ) :
    a*x + b*y ≤ √(x^2 + y^2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*y-b*x), congrArg (fun t => t * (x^2 + y^2)) h]

/- 同块的两组行张成同一子空间，所以对块常数的对角矩阵，
   用 V 或 W 拉回得到相同的二次型。 -/
private theorem transport {p : Fin n → Fin n} {U V W : Mat n}
    (h : frames p U V W) (d : Fin n → ℝ) :
    Vᵀ * diagonal (d ∘ p) * V = Wᵀ * diagonal (d ∘ p) * W := by
  obtain ⟨_, hv, hw, hoff⟩ := h
  let D := diagonal (d ∘ p)
  have comm : D * (V * Wᵀ) = V * Wᵀ * D := by
    ext i j
    unfold D
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : p i = p j
    · simp [hij, mul_comm]
    · simp [hoff i j hij]
  have hv' := mul_eq_one_comm.mp hv
  have hw' := mul_eq_one_comm.mp hw
  change Vᵀ * D * V = Wᵀ * D * W
  calc
    _ = Vᵀ * (D * (V * Wᵀ)) * W := by simp only [mul_assoc, hw', mul_one]
    _ = Vᵀ * (V * Wᵀ * D) * W := by rw [comm]
    _ = _ := by simp only [← mul_assoc, hv', one_mul]

private theorem gramL {U V : Mat n} (hv : V * Vᵀ = 1) (a : Fin n → ℝ) :
    (U * diagonal a * V) * (U * diagonal a * V)ᵀ =
      U * diagonal (fun i => a i ^ 2) * Uᵀ := by
  rw [transpose_mul, transpose_mul, diagonal_transpose,
      ← mul_assoc, mul_assoc (U * diagonal a) V, hv, mul_one,
      ← mul_assoc, mul_assoc U, diagonal_mul_diagonal]
  simp only [sq]

private theorem gramR {U V : Mat n} (hu : U * Uᵀ = 1) (a : Fin n → ℝ) :
    (U * diagonal a * V)ᵀ * (U * diagonal a * V) =
      Vᵀ * diagonal (fun i => a i ^ 2) * V := by
  have hu' := mul_eq_one_comm.mp hu
  simpa only [transpose_mul, diagonal_transpose, transpose_transpose, mul_assoc]
    using gramL (U := Vᵀ) (V := Uᵀ) (by rw [transpose_transpose, hu']) a

private def assemble (p : Fin n → Fin n) (U V W : Mat n) (a b : Fin n → ℝ) : Pair n :=
  (U * diagonal (a ∘ p) * V, U * diagonal (b ∘ p) * W)

private theorem assemble_mem {p : Fin n → Fin n} {U V W : Mat n}
    (h : frames p U V W) {a b : Fin n → ℝ} (hc : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    assemble p U V W a b ∈ balanced n := by
  have hd : diagonal (fun i => (a (p i)) ^ 2) + diagonal (fun i => (b (p i)) ^ 2) =
      (1 : Mat n) := by rw [diagonal_add]; simp [hc]
  have ht := transport h (fun k => b k ^ 2)
  obtain ⟨hu, hv, hw, _⟩ := h
  unfold assemble balanced
  simp only [Set.mem_ofPred_eq, gramL hv, gramL hw, gramR hu, Function.comp_apply]
  constructor
  · rw [← add_mul, ← mul_add, hd, mul_one, hu]
  · simp only [Function.comp_def] at ht
    rw [← ht, ← add_mul, ← mul_add, hd, mul_one, mul_eq_one_comm.mp hv]

private theorem block_sum (p : Fin n → Fin n) (U V : Mat n) (a : Fin n → ℝ) :
    ∑ k, a k • blockPart p k U V = U * diagonal (a ∘ p) * V := by
  have hd : ∑ k, a k • diagonal (fun i => if p i = k then (1 : ℝ) else 0) =
      diagonal (a ∘ p) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply, mul_ite]
    · simp [Matrix.sum_apply, diagonal_apply_ne _ hij]
  rw [← hd, Finset.mul_sum, Finset.sum_mul]
  simp only [blockPart, mul_smul_comm, smul_mul_assoc]

private theorem eval_assemble (f : Pair n →ₗ[ℝ] ℝ) (p : Fin n → Fin n)
    (U V W : Mat n) (a b : Fin n → ℝ) :
    f (assemble p U V W a b) =
      ∑ k, (a k * f (blockPart p k U V, 0) + b k * f (0, blockPart p k U W)) := by
  have he : assemble p U V W a b =
      ∑ k, (a k • (blockPart p k U V, (0 : Mat n)) +
        b k • ((0 : Mat n), blockPart p k U W)) := by
    apply Prod.ext <;> simp [assemble, Prod.fst_sum, Prod.snd_sum, block_sum]
  rw [he, map_sum]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem attained (f : Pair n →ₗ[ℝ] ℝ) {p : Fin n → Fin n} {U V W : Mat n}
    (h : frames p U V W) : ∃ X ∈ balanced n, f X = score f p U V W := by
  choose a b hc he using fun k => circleMax (f (blockPart p k U V, 0))
    (f (0, blockPart p k U W))
  refine ⟨_, assemble_mem h hc, ?_⟩
  rw [eval_assemble]
  exact sum_congr rfl fun i _ => he i

/- 在左 Gram 矩阵的特征基中，C 和 D 的行长平方互补。
   列 Gram 方程还保证不同特征值对应的行交叉正交。 -/
private theorem cross {C D : Mat n} {d e : Fin n → ℝ}
    (hc : C * Cᵀ = diagonal d) (hd : D * Dᵀ = diagonal e)
    (hde : ∀ i, d i + e i = 1) (hcol : Cᵀ * C + Dᵀ * D = 1)
    {i j : Fin n} (hne : d i ≠ d j) : C i ⬝ᵥ D j = 0 := by
  have h : diagonal d * (C * Dᵀ) + C * Dᵀ * diagonal e = C * Dᵀ := by
    rw [← hc, ← hd]
    calc
      _ = C * (Cᵀ * C + Dᵀ * D) * Dᵀ := by simp only [mul_add, add_mul, mul_assoc]
      _ = C * Dᵀ := by rw [hcol, mul_one]
  have he := congrArg (fun M : Mat n => M i j) h
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal] at he
  change (C * Dᵀ) i j = 0
  apply (mul_eq_zero.mp (show (d i - d j) * (C * Dᵀ) i j = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hne)
  linear_combination he - (C * Dᵀ) i j * hde j

private theorem row_sq {C : Mat n} {d : Fin n → ℝ} (hc : C * Cᵀ = diagonal d)
    (i : Fin n) : C i ⬝ᵥ C i = d i := by
  change (C * Cᵀ) i i = d i
  rw [hc, diagonal_apply_eq]

private theorem row_nonneg {C : Mat n} {d : Fin n → ℝ} (hc : C * Cᵀ = diagonal d)
    (i : Fin n) : 0 ≤ d i := by
  rw [← row_sq hc i]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

private theorem row_perp {C : Mat n} {d : Fin n → ℝ} (hc : C * Cᵀ = diagonal d)
    {i j : Fin n} (hne : i ≠ j) : C i ⬝ᵥ C j = 0 := by
  change (C * Cᵀ) i j = 0
  rw [hc, diagonal_apply_ne _ hne]

private def unitRows (C D : Mat n) (d : Fin n → ℝ) : Mat n :=
  fun i => if d i = 0 then D i else (√(d i))⁻¹ • C i

private theorem recover {C : Mat n} (D : Mat n) {d : Fin n → ℝ}
    (hc : C * Cᵀ = diagonal d) :
    diagonal (fun i => √(d i)) * unitRows C D d = C := by
  ext i j
  rw [diagonal_mul]
  by_cases hz : d i = 0
  · have hr := dotProduct_self_eq_zero.mp ((row_sq hc i).trans hz)
    simp [hz, hr]
  · have hp := Real.sqrt_pos.mpr ((row_nonneg hc i).lt_of_ne (Ne.symm hz))
    simp only [unitRows, if_neg hz, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

private theorem unitRows_orth {C D : Mat n} {d e : Fin n → ℝ}
    (hc : C * Cᵀ = diagonal d) (hd : D * Dᵀ = diagonal e)
    (hde : ∀ i, d i + e i = 1) (hcol : Cᵀ * C + Dᵀ * D = 1) :
    unitRows C D d * (unitRows C D d)ᵀ = 1 := by
  ext i j
  change unitRows C D d i ⬝ᵥ unitRows C D d j = (1 : Mat n) i j
  rw [one_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hz : d i = 0
    · simp only [unitRows, if_pos hz, row_sq hd]
      linarith [hde i]
    · have hp := Real.sqrt_pos.mpr ((row_nonneg hc i).lt_of_ne (Ne.symm hz))
      simp only [unitRows, if_neg hz, smul_dotProduct, dotProduct_smul, smul_eq_mul, row_sq hc]
      field_simp
      exact (Real.sq_sqrt (row_nonneg hc i)).symm
  rw [if_neg hij]
  by_cases hi : d i = 0 <;> by_cases hj : d j = 0
  · simp only [unitRows, if_pos hi, if_pos hj, row_perp hd hij]
  · have hh := cross hc hd hde hcol (i := j) (j := i) (by rwa [hi])
    rw [dotProduct_comm] at hh
    simp only [unitRows, if_pos hi, if_neg hj, dotProduct_smul, hh, smul_zero]
  · have hh := cross hc hd hde hcol (i := i) (j := j) (by rwa [hj])
    simp only [unitRows, if_neg hi, if_pos hj, smul_dotProduct, hh, smul_zero]
  · simp only [unitRows, if_neg hi, if_neg hj, smul_dotProduct, dotProduct_smul,
      row_perp hc hij, smul_zero]

private theorem unitRows_cross {C D : Mat n} {d e : Fin n → ℝ}
    (hc : C * Cᵀ = diagonal d) (hd : D * Dᵀ = diagonal e)
    (hde : ∀ i, d i + e i = 1) (hcol : Cᵀ * C + Dᵀ * D = 1)
    {i j : Fin n} (hne : d i ≠ d j) :
    (unitRows C D d * (unitRows D C e)ᵀ) i j = 0 := by
  have hij : i ≠ j := fun h => hne (congrArg d h)
  have h1 := cross hc hd hde hcol hne
  have h2 := cross hc hd hde hcol hne.symm
  rw [dotProduct_comm] at h2
  change unitRows C D d i ⬝ᵥ unitRows D C e j = 0
  by_cases hi : d i = 0 <;> by_cases hj : e j = 0 <;>
    simp [unitRows, hi, hj, smul_dotProduct, dotProduct_smul, h1, h2,
      row_perp hc hij, row_perp hd hij]

private theorem spectral (A : Mat n) :
    ∃ (U : Mat n) (d : Fin n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * (A * Aᵀ) * U = diagonal d := by
  have hh : (A * Aᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self A
  refine ⟨hh.eigenvectorUnitary, hh.eigenvalues, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hh.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hh.conjStarAlgAut_star_eigenvectorUnitary

private theorem rotate {A B U : Mat n} (hu : U * Uᵀ = 1)
    (hrow : A * Aᵀ + B * Bᵀ = 1) (hcol : Aᵀ * A + Bᵀ * B = 1) {d : Fin n → ℝ}
    (hd : Uᵀ * (A * Aᵀ) * U = diagonal d) :
    (Uᵀ * A) * (Uᵀ * A)ᵀ = diagonal d ∧
    (Uᵀ * B) * (Uᵀ * B)ᵀ = diagonal (fun i => 1 - d i) ∧
    (Uᵀ * A)ᵀ * (Uᵀ * A) + (Uᵀ * B)ᵀ * (Uᵀ * B) = 1 := by
  have eqL (M : Mat n) : (Uᵀ * M) * (Uᵀ * M)ᵀ = Uᵀ * (M * Mᵀ) * U := by
    simp only [transpose_mul, transpose_transpose, mul_assoc]
  have eqR (M : Mat n) : (Uᵀ * M)ᵀ * (Uᵀ * M) = Mᵀ * M := by
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc U, hu, one_mul]
  refine ⟨(eqL A).trans hd, ?_, by rw [eqR, eqR, hcol]⟩
  rw [eqL]
  apply add_left_cancel (a := diagonal d)
  rw [diagonal_add] -- 仅合并右侧的对角矩阵
  rw [← hd, ← add_mul, ← mul_add, hrow, mul_one, mul_eq_one_comm.mp hu]
  simp

/- 每个特征值用一个坐标编号。空维数时也不需要选择默认坐标。 -/
private theorem labels (d : Fin n → ℝ) :
    ∃ p : Fin n → Fin n, (∀ i, d (p i) = d i) ∧ ∀ i j, d i = d j → p i = p j := by
  let r : Set.range d → Fin n := fun x => x.property.choose
  refine ⟨fun i => r ⟨d i, i, rfl⟩, fun i => ?_, fun i j h => congrArg r (Subtype.ext h)⟩
  exact (show d i ∈ Set.range d from ⟨i, rfl⟩).choose_spec

private theorem decompose {X : Pair n} (hx : X ∈ balanced n) :
    ∃ (p : Fin n → Fin n) (U V W : Mat n) (a b : Fin n → ℝ),
      frames p U V W ∧ (∀ k, a k ^ 2 + b k ^ 2 = 1) ∧ X = assemble p U V W a b := by
  obtain ⟨U, d, hu, hd⟩ := spectral X.1
  let C := Uᵀ * X.1
  let D := Uᵀ * X.2
  let e := fun i => 1 - d i
  have hde (i) : d i + e i = 1 := by simp [e]
  obtain ⟨hc, he, hcol⟩ := rotate hu hx.1 hx.2 hd
  obtain ⟨p, hp, hp'⟩ := labels d
  let a := fun i => √(d i)
  let b := fun i => √(e i)
  have ha : a ∘ p = a := by funext i; simp [a, hp]
  have hb : b ∘ p = b := by funext i; simp [b, e, hp]
  refine ⟨p, U, unitRows C D d, unitRows D C e, a, b,
    ⟨hu, unitRows_orth hc he hde hcol, unitRows_orth he hc
      (fun i => (add_comm _ _).trans (hde i)) ((add_comm _ _).trans hcol),
      fun i j hij => unitRows_cross hc he hde hcol (mt (hp' i j) hij)⟩, ?_, ?_⟩
  · intro k
    unfold a b e
    rw [Real.sq_sqrt (row_nonneg hc k), Real.sq_sqrt (row_nonneg he k)]
    exact hde k
  · unfold assemble
    rw [ha, hb, mul_assoc, mul_assoc U (diagonal b), recover D hc, recover C he,
      ← mul_assoc, ← mul_assoc, hu, one_mul, one_mul]

private theorem dominates {X : Pair n} (hx : X ∈ convexHull ℝ (balanced n))
    (f : Pair n →ₗ[ℝ] ℝ) :
    ∃ (p : Fin n → Fin n) (U V W : Mat n), frames p U V W ∧ f X ≤ score f p U V W := by
  have hne : (balanced n).Nonempty := ⟨(1, 0), by simp [balanced]⟩
  obtain ⟨Y, hy, hmax⟩ := (compactBalanced n).exists_isMaxOn hne
    f.continuous_of_finiteDimensional.continuousOn
  have hxy : f X ≤ f Y :=
    convexHull_min (s := balanced n) (fun _ hz => hmax hz)
      (convex_halfSpace_le f.isLinear (f Y)) hx
  obtain ⟨p, U, V, W, a, b, hf, hc, he⟩ := decompose hy
  refine ⟨p, U, V, W, hf, hxy.trans ?_⟩
  rw [he, eval_assemble]
  exact sum_le_sum fun i _ => circleLe (hc i) _ _

end
end OMA.S_mo_108500_c2

open OMA.S_mo_108500_c2

theorem OMA.solution : type_of% @OMA.S_mo_108500_c2.main := by
  intro n X
  refine ⟨fun hx f => dominates hx f, ?_⟩
  intro h
  by_contra hx
  obtain ⟨f, t, ht, hX⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (compactHull (compactBalanced n)).isClosed hx
  obtain ⟨p, U, V, W, hf, hs⟩ := h f.toLinearMap
  obtain ⟨Y, hy, he⟩ := attained f.toLinearMap hf
  have hxy : f X ≤ f Y := hs.trans_eq he.symm
  exact (not_lt_of_ge hxy) ((ht Y (subset_convexHull ℝ _ hy)).trans hX)
