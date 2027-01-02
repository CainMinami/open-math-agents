import OMAStatements.S_oeis_a072901_c2

open OMA.S_oeis_a072901_c2 NumberField Polynomial Module
open scoped NumberField

namespace A072901

private lemma quadratic {n : ℕ} (hn : ¬ IsSquare n) :
    finrank ℚ (sqrtField n) = 2 := by
  have hne : finrank ℚ (sqrtField n) ≠ 1 := by
    intro h
    exact irrational_sqrt_natCast_iff.mpr hn
      (IntermediateField.mem_bot.mp (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h))
  have hpos := Module.finrank_pos (R := ℚ) (M := sqrtField n)
  have hle : finrank ℚ (sqrtField n) ≤ 2 := by
    let f : ℚ[X] := X ^ 2 - C (n : ℚ)
    have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
    have hz : aeval (Real.sqrt (n : ℝ)) f = 0 := by
      simp [f, Real.sq_sqrt (Nat.cast_nonneg n)]
    unfold sqrtField
    rw [IntermediateField.adjoin.finrank ⟨f, hf, hz⟩]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ _ hz) hf.ne_zero).trans
      (by unfold f; rw [natDegree_X_pow_sub_C])
  omega

private lemma rational {n : ℕ} (hn : IsSquare n) :
    discr (sqrtField n) = 1 := by
  have hbot : sqrtField n = ⊥ := by
    apply IntermediateField.adjoin_eq_bot_iff.mpr
    apply Set.singleton_subset_iff.mpr
    apply IntermediateField.mem_bot.mpr
    exact not_not.mp (mt irrational_sqrt_natCast_iff.mp (not_not.mpr hn))
  exact (discr_eq_discr_of_algEquiv _ ((IntermediateField.equivOfEq hbot).trans
    (IntermediateField.botEquiv ℚ ℝ))).trans Rat.numberField_discr

/- 两个乘法矩阵可交换。把迹配对的行列式写成一个平方减去 4 的倍数。 -/
private lemma trace_det (A B : Matrix (Fin 2) (Fin 2) ℤ) (h : A * B = B * A) :
    (A * A).trace * (B * B).trace - (A * B).trace * (B * A).trace =
    (A.trace * B.trace - (A * B).trace) ^ 2 - 4 * (A.det * B.det) := by
  have hz : (A * B - B * A).det = 0 := by rw [h, sub_self, Matrix.det_zero]
  calc
    _ = (A.trace * B.trace - (A * B).trace) ^ 2 - 4 * (A.det * B.det) +
         2 * (A * B - B * A).det := by
          simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply,
            Matrix.mul_apply, Fin.sum_univ_two]
          ring
    _ = _ := by rw [hz]; ring

variable {K : Type} [Field K] [NumberField K]

private lemma discr_form (b : Basis (Fin 2) ℤ (𝓞 K)) :
    ∃ t u : ℤ, discr K = t ^ 2 - 4 * u := by
  let A := Algebra.leftMulMatrix b (b 0)
  let B := Algebra.leftMulMatrix b (b 1)
  refine ⟨A.trace * B.trace - (A * B).trace, A.det * B.det, ?_⟩
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.trace_eq_matrix_trace b, map_mul]
  apply trace_det
  rw [← map_mul (Algebra.leftMulMatrix b), ← map_mul (Algebra.leftMulMatrix b), mul_comm]

omit [NumberField K] in
private lemma root_trace {n : ℕ} (hn : ¬ IsSquare n)
    (b : Basis (Fin 2) ℤ (𝓞 K)) (x : 𝓞 K) (hx : x ^ 2 = n) :
    Algebra.trace ℤ (𝓞 K) x = 0 := by
  let A := Algebra.leftMulMatrix b x
  have ha : A * A = (n : Matrix (Fin 2) (Fin 2) ℤ) := by
    unfold A
    rw [← map_mul, ← sq, hx, map_natCast]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) ha
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) ha
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply] at h00 h01
  have hne : A 0 1 ≠ 0 := by
    intro h
    apply hn
    apply Int.isSquare_natCast_iff.mp
    exact ⟨A 0 0, by simpa [h] using h00.symm⟩
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
  apply (mul_eq_zero.mp (show A 0 1 * (A 0 0 + A 1 1) = 0 by
    rw [mul_add, mul_comm (A 0 1) (A 0 0), h01])).resolve_left hne

private noncomputable def coordDet (b : Basis (Fin 2) ℤ (𝓞 K)) (x : 𝓞 K) : ℤ :=
  (b.toMatrix ![1, x]).det

omit [NumberField K] in
private lemma coord_affine (b : Basis (Fin 2) ℤ (𝓞 K)) (y : 𝓞 K) (c a : ℤ) :
    coordDet b (c • y + a • (1 : 𝓞 K)) = c * coordDet b y := by
  simp only [coordDet, Matrix.det_fin_two, Basis.toMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

private lemma discr_root {n : ℕ} (hn : ¬ IsSquare n)
    (b : Basis (Fin 2) ℤ (𝓞 K)) (x : 𝓞 K) (hx : x ^ 2 = n) :
    4 * (n : ℤ) = coordDet b x ^ 2 * discr K := by
  have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix ![1, x])
  rw [b.toMatrix_map_vecMul, NumberField.discr_eq_discr K b] at hd
  refine Eq.trans ?_ hd
  have tr (m : ℤ) : Algebra.trace ℤ (𝓞 K) (m : 𝓞 K) = 2 * m := by
    simpa using Algebra.trace_algebraMap_of_basis b m
  have tr1 := tr 1
  have trn := tr n
  simp only [Int.cast_one, mul_one, Int.cast_natCast] at tr1 trn
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr1, root_trace hn b x hx,
    ← sq, hx, trn]
  ring

omit [NumberField K] in
private lemma integral_sq {m : ℕ} {z : K} (hz : z ^ 2 = m) : IsIntegral ℤ z := by
  refine ⟨X ^ 2 - C (m : ℤ), monic_X_pow_sub_C _ (by decide), ?_⟩
  simp [hz]

omit [NumberField K] in
private lemma lift_integer {z : K} (hz : IsIntegral ℤ z) :
    ∃ w : 𝓞 K, algebraMap (𝓞 K) K w = z := ⟨⟨z, hz⟩, rfl⟩

private lemma exists_root (n : ℕ) : ∃ x : 𝓞 (sqrtField n), x ^ 2 = n := by
  let z : sqrtField n := IntermediateField.AdjoinSimple.gen ℚ (Real.sqrt n)
  have hz : z ^ 2 = n := by
    apply Subtype.ext
    change (Real.sqrt (n : ℝ)) ^ 2 = ((n : sqrtField n) : ℝ)
    simp [Real.sq_sqrt (Nat.cast_nonneg n)]
  obtain ⟨w, hw⟩ := lift_integer (integral_sq hz)
  refine ⟨w, RingOfIntegers.coe_injective ?_⟩
  rw [map_pow, hw, map_natCast, hz]

/- 若整基坐标的行列式是单位，则根不可能是另一整数的非平凡整数倍，
   即使允许平移一个有理整数也一样。 -/
omit [NumberField K] in
private lemma primitive_root (b : Basis (Fin 2) ℤ (𝓞 K)) {x : 𝓞 K}
    (hu : IsUnit (coordDet b x)) (y : 𝓞 K) (c a : ℤ)
    (h : x = c • y + a • (1 : 𝓞 K)) : IsUnit c := by
  rw [h, coord_affine] at hu
  exact isUnit_of_mul_isUnit_left hu

private lemma necessary {n : ℕ} (hn : 1 < n)
    (b : Basis (Fin 2) ℤ (𝓞 K)) {x : 𝓞 K} (hx : x ^ 2 = n)
    (hu : IsUnit (coordDet b x)) : Squarefree n ∧ (n % 4 = 2 ∨ n % 4 = 3) := by
  have hxK : (x : K) ^ 2 = n := by
    simpa using congrArg (algebraMap (𝓞 K) K) hx
  have hsf : Squarefree n := by
    intro d hd
    obtain ⟨m, hm⟩ := hd
    have hd0 : d ≠ 0 := by intro he; rw [he, zero_mul, zero_mul] at hm; omega
    have hdk : (d : K) ≠ 0 := by exact_mod_cast hd0
    have hy : ((x : K) / d) ^ 2 = m := by
      rw [div_pow, hxK, hm]
      push_cast
      field_simp
    obtain ⟨w, hw⟩ := lift_integer (integral_sq hy)
    have hdunit := primitive_root b hu w (d : ℤ) 0 (by
      apply RingOfIntegers.coe_injective
      rw [zero_smul, add_zero, Algebra.smul_def, map_mul, hw]
      simp only [algebraMap_int_eq, map_natCast, RingOfIntegers.coe_eq_algebraMap]
      field_simp)
    simpa [Nat.isUnit_iff, Int.isUnit_iff_natAbs_eq] using hdunit
  refine ⟨hsf, ?_⟩
  have h0 : n % 4 ≠ 0 := by
    intro h
    have h2 := hsf 2 (Nat.dvd_of_mod_eq_zero h)
    norm_num [Nat.isUnit_iff] at h2
  have h1 : n % 4 ≠ 1 := by
    intro h
    let k := n / 4
    have hk : n = 4 * k + 1 := by unfold k; omega
    let y := ((x : K) + 1) / 2
    have hy : IsIntegral ℤ y := by
      refine ⟨X ^ 2 - (X + C (k : ℤ)), monic_X_pow_sub (by rw [degree_X_add_C]; decide), ?_⟩
      change aeval y (X ^ 2 - (X + C (k : ℤ))) = 0
      simp
      have he : (x : K) ^ 2 = 4 * (k : K) + 1 := by rw [hxK, hk]; push_cast; rfl
      unfold y
      linear_combination he / 4
    obtain ⟨w, hw⟩ := lift_integer hy
    have h2 := primitive_root b hu w 2 (-1) (by
      apply RingOfIntegers.coe_injective
      rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, hw]
      have htwo : algebraMap (𝓞 K) K 2 = 2 := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [y, RingOfIntegers.coe_eq_algebraMap, htwo]
      ring)
    norm_num [Int.isUnit_iff] at h2
  omega

private lemma sufficient {n : ℕ} (hs : Squarefree n) (hr : n % 4 = 2 ∨ n % 4 = 3)
    {D d : ℤ} (hd : 4 * (n : ℤ) = d ^ 2 * D) (hf : ∃ t u : ℤ, D = t ^ 2 - 4 * u) :
    D = 4 * (n : ℤ) := by
  rcases Int.even_or_odd d with ⟨e, he⟩ | ho
  · obtain ⟨t, u, ht⟩ := hf
    rw [he, ht] at hd
    have heq : (n : ℤ) = (e * t) ^ 2 - 4 * (e ^ 2 * u) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination hd
    have hsquare : (e * t) ^ 2 % 4 = 0 ∨ (e * t) ^ 2 % 4 = 1 := by
      rcases Int.even_or_odd (e * t) with ⟨v, hv⟩ | hv
      · left
        rw [hv, show (v + v) ^ 2 = 4 * v ^ 2 by ring]
        omega
      · exact Or.inr (Int.sq_mod_four_eq_one_of_odd hv)
    omega
  · have hcop : IsCoprime (d ^ 2) 4 := by
      have := Int.sq_mod_four_eq_one_of_odd ho
      refine ⟨1, -(d ^ 2 / 4), ?_⟩
      omega
    have hv : d ^ 2 ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_left ⟨D, hd⟩
    have hu := Int.squarefree_natCast.mpr hs d (by rwa [← sq])
    have hsq := sq_eq_one_iff.mpr (Int.isUnit_iff.mp hu)
    rw [hsq, one_mul] at hd
    exact hd.symm

end A072901

open A072901

theorem OMA.solution : type_of% @OMA.S_oeis_a072901_c2.main := by
  intro n hn _
  by_cases h : IsSquare n
  · rw [rational h]
    constructor
    · intro he
      omega
    · rintro ⟨hs, _⟩
      obtain ⟨d, hd⟩ := h
      have hu := Nat.isUnit_iff.mp (hs d (dvd_of_eq hd.symm))
      rw [hu] at hd
      omega
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 (sqrtField n))
    ((RingOfIntegers.rank _).trans (quadratic h))
  obtain ⟨x, hx⟩ := exists_root n
  have hd := discr_root h b x hx
  constructor
  · intro he
    have hsq : coordDet b x ^ 2 = 1 := by
      apply mul_right_cancel₀ (discr_ne_zero (sqrtField n))
      rw [← hd, one_mul, he]
    exact necessary hn b hx (Int.isUnit_iff.mpr (sq_eq_one_iff.mp hsq))
  · rintro ⟨hs, hr⟩
    exact sufficient hs hr hd (discr_form b)
