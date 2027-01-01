import OMAStatements.S_mo_371731_c2

open Matrix OMA.S_mo_371731_c2

namespace FourLattice

private lemma cancelScale {c : ℤ} (hc : c ≠ 0) {A B : Mat} (h : c • A = c • B) : A = B := by
  ext i j
  exact mul_left_cancel₀ hc (congrArg (fun M : Mat => M i j) h)

private lemma rows {T : Mat} {q : ℤ} (hq : q ≠ 0)
    (h : Tᵀ * T = q • (1 : Mat)) (hd : T.det = q ^ 2) :
    T * Tᵀ = q • (1 : Mat) := by
  apply cancelScale (show T.det ≠ 0 by rw [hd]; exact pow_ne_zero _ hq)
  calc
    _ = (T * Tᵀ) * (T * T.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = T * (Tᵀ * T) * T.adjugate := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_adjugate, smul_comm]

private def cols (x y z w : Vec) : Mat := Matrix.of fun i => ![x i, y i, z i, w i]

private lemma mulCols (M : Mat) (x y z w : Vec) :
    M * cols x y z w = cols (M *ᵥ x) (M *ᵥ y) (M *ᵥ z) (M *ᵥ w) := by
  ext i j
  fin_cases j <;> rfl

private def unitVec (a : Fin 4) : Vec := fun i => (1 : Mat) i a

private lemma actUnit (M : Mat) (a : Fin 4) : M *ᵥ unitVec a = fun i => M i a := by
  funext i
  exact congrArg (fun A : Mat => A i a) (Matrix.mul_one M)

private lemma actCol {T : Mat} {q : ℤ} (h : Tᵀ * T = q • (1 : Mat)) (a : Fin 4) :
    Tᵀ *ᵥ (fun i => T i a) = q • unitVec a := by
  funext i
  exact congrArg (fun A : Mat => A i a) h

private lemma leftDet (a : Vec) : (leftQ a).det = norm4 a ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, leftQ, norm4]
  ring

private lemma leftNorm (a : Vec) : (leftQ a)ᵀ * leftQ a = norm4 a • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, leftQ, norm4] <;> ring

private lemma rightDet (a : Vec) : (rightQ a).det = norm4 a ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, rightQ, norm4]
  ring

private lemma rightNorm (a : Vec) : (rightQ a)ᵀ * rightQ a = norm4 a • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, rightQ, norm4] <;> ring

private lemma productNorm (a b : Vec) :
    (leftQ a * rightQ b)ᵀ * (leftQ a * rightQ b) =
      (norm4 a * norm4 b) • (1 : Mat) := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leftQ a)ᵀ, leftNorm,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, rightNorm, smul_smul]

private lemma detCols (x y z w : Vec) (q : ℤ) :
    (cols (q • x) (q • y) z w).det = q ^ 2 * (cols x y z w).det := by
  have he : cols (q • x) (q • y) z w = cols x y z w * diagonal ![q,q,1,1] := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases j <;> simp [cols, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [sq, mul_comm]

/- 用 Tᵀ 左乘列矩阵 (Tₐ,Tᵦ,eᵢ,eⱼ)，再比较行列式得到互补子式等式。
此处的符号由保向条件确定。 -/
private lemma dual {T : Mat} {q : ℤ} (hq : q ≠ 0) (h : Tᵀ * T = q • (1 : Mat))
    (hd : T.det = q ^ 2) (a b i j : Fin 4) :
    (cols (fun r => T r a) (fun r => T r b) (unitVec i) (unitVec j)).det =
    (cols (unitVec a) (unitVec b) (fun r => T i r) (fun r => T j r)).det := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  have e := Matrix.det_mul Tᵀ (cols (fun r => T r a) (fun r => T r b) (unitVec i) (unitVec j))
  rw [det_transpose, hd, mulCols, actCol h, actCol h, actUnit, actUnit, detCols] at e
  exact e.symm

private lemma detF01 (x y : Vec) :
    (cols (unitVec 0) (unitVec 1) x y).det = x 2 * y 3 - x 3 * y 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS01 (x y : Vec) :
    (cols x y (unitVec 0) (unitVec 1)).det = x 2 * y 3 - x 3 * y 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detF02 (x y : Vec) :
    (cols (unitVec 0) (unitVec 2) x y).det = x 3 * y 1 - x 1 * y 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS02 (x y : Vec) :
    (cols x y (unitVec 0) (unitVec 2)).det = x 3 * y 1 - x 1 * y 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detF03 (x y : Vec) :
    (cols (unitVec 0) (unitVec 3) x y).det = x 1 * y 2 - x 2 * y 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS03 (x y : Vec) :
    (cols x y (unitVec 0) (unitVec 3)).det = x 1 * y 2 - x 2 * y 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detF12 (x y : Vec) :
    (cols (unitVec 1) (unitVec 2) x y).det = x 0 * y 3 - x 3 * y 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS12 (x y : Vec) :
    (cols x y (unitVec 1) (unitVec 2)).det = x 0 * y 3 - x 3 * y 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detF13 (x y : Vec) :
    (cols (unitVec 1) (unitVec 3) x y).det = x 2 * y 0 - x 0 * y 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS13 (x y : Vec) :
    (cols x y (unitVec 1) (unitVec 3)).det = x 2 * y 0 - x 0 * y 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detF23 (x y : Vec) :
    (cols (unitVec 2) (unitVec 3) x y).det = x 0 * y 1 - x 1 * y 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

private lemma detS23 (x y : Vec) :
    (cols x y (unitVec 2) (unitVec 3)).det = x 0 * y 1 - x 1 * y 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, cols, unitVec, Matrix.one_apply]
  ring

/- 取 T 与十六个两两正交的矩阵 L(eᵢ)R(eⱼ) 的 Frobenius 内积。
保留公因子 4，避免引入分母。 -/
private def coeff (T : Mat) : Mat :=
  !![T 0 0 + T 1 1 + T 2 2 + T 3 3,
     -T 0 1 + T 1 0 + T 2 3 - T 3 2,
     -T 0 2 - T 1 3 + T 2 0 + T 3 1,
     -T 0 3 + T 1 2 - T 2 1 + T 3 0;
     -T 0 1 + T 1 0 - T 2 3 + T 3 2,
     -T 0 0 - T 1 1 + T 2 2 + T 3 3,
     T 0 3 - T 1 2 - T 2 1 + T 3 0,
     -T 0 2 - T 1 3 - T 2 0 - T 3 1;
     -T 0 2 + T 1 3 + T 2 0 - T 3 1,
     -T 0 3 - T 1 2 - T 2 1 - T 3 0,
     -T 0 0 + T 1 1 - T 2 2 + T 3 3,
     T 0 1 + T 1 0 - T 2 3 - T 3 2;
     -T 0 3 - T 1 2 + T 2 1 + T 3 0,
     T 0 2 - T 1 3 + T 2 0 - T 3 1,
     -T 0 1 - T 1 0 - T 2 3 - T 3 2,
     -T 0 0 + T 1 1 + T 2 2 - T 3 3]

private lemma six (P : Fin 4 → Fin 4 → Prop) (refl : ∀ i, P i i)
    (flip : ∀ i j, P i j → P j i)
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) : ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | apply refl | assumption | (apply flip; assumption)

private def crossEq (M : Mat) (i j k l : Fin 4) : Prop :=
  M i k * M j l = M i l * M j k

private lemma allMinors (M : Mat)
    (h0101 : crossEq M 0 1 0 1) (h0102 : crossEq M 0 1 0 2) (h0103 : crossEq M 0 1 0 3)
    (h0112 : crossEq M 0 1 1 2) (h0113 : crossEq M 0 1 1 3) (h0123 : crossEq M 0 1 2 3)
    (h0201 : crossEq M 0 2 0 1) (h0202 : crossEq M 0 2 0 2) (h0203 : crossEq M 0 2 0 3)
    (h0212 : crossEq M 0 2 1 2) (h0213 : crossEq M 0 2 1 3) (h0223 : crossEq M 0 2 2 3)
    (h0301 : crossEq M 0 3 0 1) (h0302 : crossEq M 0 3 0 2) (h0303 : crossEq M 0 3 0 3)
    (h0312 : crossEq M 0 3 1 2) (h0313 : crossEq M 0 3 1 3) (h0323 : crossEq M 0 3 2 3)
    (h1201 : crossEq M 1 2 0 1) (h1202 : crossEq M 1 2 0 2) (h1203 : crossEq M 1 2 0 3)
    (h1212 : crossEq M 1 2 1 2) (h1213 : crossEq M 1 2 1 3) (h1223 : crossEq M 1 2 2 3)
    (h1301 : crossEq M 1 3 0 1) (h1302 : crossEq M 1 3 0 2) (h1303 : crossEq M 1 3 0 3)
    (h1312 : crossEq M 1 3 1 2) (h1313 : crossEq M 1 3 1 3) (h1323 : crossEq M 1 3 2 3)
    (h2301 : crossEq M 2 3 0 1) (h2302 : crossEq M 2 3 0 2) (h2303 : crossEq M 2 3 0 3)
    (h2312 : crossEq M 2 3 1 2) (h2313 : crossEq M 2 3 1 3) (h2323 : crossEq M 2 3 2 3)
    : ∀ i j k l, crossEq M i j k l := by
  apply six (fun i j => ∀ k l, crossEq M i j k l)
  · intro i k l
    exact mul_comm _ _
  · intro i j h k l
    unfold crossEq
    rw [mul_comm, h l k, mul_comm (M i k)]
  all_goals
    apply six (crossEq M _ _)
    · intro k; rfl
    · intro k l h; exact Eq.symm h
    all_goals assumption

/- 系数矩阵的每个二阶子式都是行、列 Gram 等式与互补子式等式的线性组合。 -/
set_option maxHeartbeats 8000000 in
private lemma rankOne {T : Mat} {q : ℤ} (hq : q ≠ 0) (h : Tᵀ * T = q • (1 : Mat))
    (hd : T.det = q ^ 2) : ∀ i j k l, crossEq (coeff T) i j k l := by
  have hr := rows hq h hd
  have r01 := Matrix.ext_iff.mpr hr 0 1
  have r02 := Matrix.ext_iff.mpr hr 0 2
  have r03 := Matrix.ext_iff.mpr hr 0 3
  have r12 := Matrix.ext_iff.mpr hr 1 2
  have r13 := Matrix.ext_iff.mpr hr 1 3
  have r23 := Matrix.ext_iff.mpr hr 2 3
  have r00 := Matrix.ext_iff.mpr hr 0 0
  have r11 := Matrix.ext_iff.mpr hr 1 1
  have r22 := Matrix.ext_iff.mpr hr 2 2
  have r33 := Matrix.ext_iff.mpr hr 3 3
  have c01 := Matrix.ext_iff.mpr h 0 1
  have c02 := Matrix.ext_iff.mpr h 0 2
  have c03 := Matrix.ext_iff.mpr h 0 3
  have c12 := Matrix.ext_iff.mpr h 1 2
  have c13 := Matrix.ext_iff.mpr h 1 3
  have c23 := Matrix.ext_iff.mpr h 2 3
  have c00 := Matrix.ext_iff.mpr h 0 0
  have c11 := Matrix.ext_iff.mpr h 1 1
  have c22 := Matrix.ext_iff.mpr h 2 2
  have d0101 := dual hq h hd 0 1 0 1
  rw [detS01, detF01] at d0101
  have d0102 := dual hq h hd 0 1 0 2
  rw [detS02, detF01] at d0102
  have d0103 := dual hq h hd 0 1 0 3
  rw [detS03, detF01] at d0103
  have d0112 := dual hq h hd 0 1 1 2
  rw [detS12, detF01] at d0112
  have d0113 := dual hq h hd 0 1 1 3
  rw [detS13, detF01] at d0113
  have d0123 := dual hq h hd 0 1 2 3
  rw [detS23, detF01] at d0123
  have d0201 := dual hq h hd 0 2 0 1
  rw [detS01, detF02] at d0201
  have d0202 := dual hq h hd 0 2 0 2
  rw [detS02, detF02] at d0202
  have d0203 := dual hq h hd 0 2 0 3
  rw [detS03, detF02] at d0203
  have d0212 := dual hq h hd 0 2 1 2
  rw [detS12, detF02] at d0212
  have d0213 := dual hq h hd 0 2 1 3
  rw [detS13, detF02] at d0213
  have d0223 := dual hq h hd 0 2 2 3
  rw [detS23, detF02] at d0223
  have d0301 := dual hq h hd 0 3 0 1
  rw [detS01, detF03] at d0301
  have d0302 := dual hq h hd 0 3 0 2
  rw [detS02, detF03] at d0302
  have d0303 := dual hq h hd 0 3 0 3
  rw [detS03, detF03] at d0303
  have d0312 := dual hq h hd 0 3 1 2
  rw [detS12, detF03] at d0312
  have d0313 := dual hq h hd 0 3 1 3
  rw [detS13, detF03] at d0313
  have d0323 := dual hq h hd 0 3 2 3
  rw [detS23, detF03] at d0323
  simp [Matrix.mul_apply, Fin.sum_univ_four] at r01 r02 r03 r12 r13 r23 r00 r11 r22 r33
  simp [Matrix.mul_apply, Fin.sum_univ_four] at c01 c02 c03 c12 c13 c23 c00 c11 c22
  apply allMinors
  all_goals simp [crossEq, coeff]
  · linear_combination r22 + r33 - c00 - c11 - 2 * d0123
  · linear_combination r03 - r12 + c03 - c12 + d0102 + d0113 - d0201 - d0223
  · linear_combination -r02 - r13 - c02 - c13 + d0103 - d0112 - d0301 - d0323
  · linear_combination r02 + r13 - c02 - c13 - d0103 + d0112 - d0301 - d0323
  · linear_combination r03 - r12 - c03 + c12 + d0102 + d0113 + d0201 + d0223
  · linear_combination r00 + r11 - c00 - c11 - 2 * d0101
  · linear_combination -r03 - r12 - c03 - c12 - d0102 + d0113 + d0201 - d0223
  · linear_combination r11 + r33 - c00 - c22 + 2 * d0213
  · linear_combination r01 - r23 + c01 - c23 + d0203 - d0212 - d0302 + d0313
  · linear_combination -r01 + r23 + c01 - c23 - d0203 + d0212 - d0302 + d0313
  · linear_combination -r00 - r22 + c00 + c22 + 2 * d0202
  · linear_combination r03 + r12 - c03 - c12 - d0102 + d0113 - d0201 + d0223
  · linear_combination r02 - r13 + c02 - c13 - d0103 - d0112 + d0301 - d0323
  · linear_combination -r01 - r23 - c01 - c23 - d0203 - d0212 + d0302 + d0313
  · linear_combination -r00 - r33 + c11 + c22 - 2 * d0312
  · linear_combination -r11 - r22 + c11 + c22 - 2 * d0303
  · linear_combination -r01 - r23 + c01 + c23 + d0203 + d0212 + d0302 + d0313
  · linear_combination -r02 + r13 + c02 - c13 - d0103 - d0112 - d0301 + d0323
  · linear_combination r02 - r13 - c02 + c13 - d0103 - d0112 - d0301 + d0323
  · linear_combination -r01 - r23 + c01 + c23 - d0203 - d0212 - d0302 - d0313
  · linear_combination r11 + r22 - c11 - c22 - 2 * d0303
  · linear_combination r00 + r33 - c11 - c22 - 2 * d0312
  · linear_combination -r01 - r23 - c01 - c23 + d0203 + d0212 - d0302 - d0313
  · linear_combination -r02 + r13 - c02 + c13 - d0103 - d0112 + d0301 - d0323
  · linear_combination r03 + r12 - c03 - c12 + d0102 - d0113 + d0201 - d0223
  · linear_combination r00 + r22 - c00 - c22 + 2 * d0202
  · linear_combination -r01 + r23 + c01 - c23 + d0203 - d0212 + d0302 - d0313
  · linear_combination r01 - r23 + c01 - c23 - d0203 + d0212 + d0302 - d0313
  · linear_combination -r11 - r33 + c00 + c22 + 2 * d0213
  · linear_combination -r03 - r12 - c03 - c12 + d0102 - d0113 - d0201 + d0223
  · linear_combination -r00 - r11 + c00 + c11 - 2 * d0101
  · linear_combination r03 - r12 - c03 + c12 - d0102 - d0113 - d0201 - d0223
  · linear_combination -r02 - r13 + c02 + c13 - d0103 + d0112 - d0301 - d0323
  · linear_combination r02 + r13 + c02 + c13 + d0103 - d0112 - d0301 - d0323
  · linear_combination r03 - r12 + c03 - c12 - d0102 - d0113 + d0201 + d0223
  · linear_combination -r22 - r33 + c00 + c11 - 2 * d0123

/- 对任一非零行应用 Bézout 等式，即使各项有公因子也能得到整向量的外积。 -/
private def aligned (M : Mat) (r : Fin 4) (v : Vec) : Prop :=
  ∀ i j, v i * M r j = M i j * v r

private lemma merge {M : Mat} {r : Fin 4} {u v : Vec}
    (hu : aligned M r u) (hv : aligned M r v) :
    ∃ w, aligned M r w ∧ w r ∣ u r ∧ w r ∣ v r := by
  let x := Int.gcdA (u r) (v r)
  let y := Int.gcdB (u r) (v r)
  let w : Vec := fun i => u i * x + v i * y
  have hw : w r = ↑(Int.gcd (u r) (v r)) := (Int.gcd_eq_gcd_ab _ _).symm
  refine ⟨w, ?_, hw.symm ▸ Int.gcd_dvd_left _ _, hw.symm ▸ Int.gcd_dvd_right _ _⟩
  intro i j
  dsimp only [w]
  linear_combination x * hu i j + y * hv i j

private lemma outer (M : Mat) (h : ∀ i j k l, crossEq M i j k l) :
    ∃ a b : Vec, ∀ i j, M i j = a i * b j := by
  by_cases hz : ∀ i j, M i j = 0
  · exact ⟨0, 0, by simp [hz]⟩
  push Not at hz
  obtain ⟨r, s, hs⟩ := hz
  have col (k : Fin 4) : aligned M r (fun i => M i k) := fun i j => h i r k j
  obtain ⟨u, hu, u0, u1⟩ := merge (col 0) (col 1)
  obtain ⟨v, hv, v2, v3⟩ := merge (col 2) (col 3)
  obtain ⟨a, ha, au, av⟩ := merge hu hv
  have dvd (j : Fin 4) : a r ∣ M r j := by
    fin_cases j
    · exact au.trans u0
    · exact au.trans u1
    · exact av.trans v2
    · exact av.trans v3
  have hn : a r ≠ 0 := ne_zero_of_dvd_ne_zero hs (dvd s)
  choose b hb using (show ∀ j, ∃ t, M r j = a r * t from dvd)
  refine ⟨a, b, fun i j => mul_right_cancel₀ hn ?_⟩
  rw [← ha i j, hb j]
  ring

set_option maxHeartbeats 1000000 in
private lemma recover {T : Mat} {a b : Vec} (h : ∀ i j, coeff T i j = a i * b j) :
    leftQ a * rightQ b = (4 : ℤ) • T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, leftQ, rightQ, ← h, coeff] <;> ring

private lemma splitSim {T : Mat} {q : ℤ} (hq : q ≠ 0)
    (h : Tᵀ * T = q • (1 : Mat)) (hd : T.det = q ^ 2) :
    ∃ a b : Vec, leftQ a * rightQ b = (4 : ℤ) • T ∧ norm4 a * norm4 b = 16 * q := by
  obtain ⟨a, b, hab⟩ := outer _ (rankOne hq h hd)
  refine ⟨a, b, recover hab, ?_⟩
  have e := productNorm a b
  rw [recover hab, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h] at e
  have ee := Matrix.ext_iff.mpr e 0 0
  change 4 * (4 * (q * 1)) = norm4 a * norm4 b * 1 at ee
  linear_combination -ee

/- 将环境空间中的映射 B X B⁻¹ 乘以 det B 以清除分母。 -/
private lemma ambient {B X : Mat} {n : ℤ}
    (hg : Xᵀ * (Bᵀ * B) * X = n • (Bᵀ * B)) (hd : X.det = n ^ 2) :
    (B * X * B.adjugate)ᵀ * (B * X * B.adjugate) =
      (B.det ^ 2 * n) • (1 : Mat) ∧
    (B * X * B.adjugate).det = (B.det ^ 2 * n) ^ 2 := by
  constructor
  · calc
      _ = B.adjugateᵀ * (Xᵀ * (Bᵀ * B) * X) * B.adjugate := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = n • ((B * B.adjugate)ᵀ * (B * B.adjugate)) := by
        rw [hg, Matrix.mul_smul, Matrix.smul_mul]
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [mul_adjugate, transpose_smul, transpose_one, Matrix.smul_mul,
          Matrix.one_mul, smul_smul, smul_smul, sq, mul_assoc, mul_comm n]
  · rw [Matrix.det_mul, Matrix.det_mul, det_adjugate, hd, Fintype.card_fin]
    norm_num
    <;> ring

private lemma smallFactor {x y C : ℤ} {p : ℕ} (hp : p.Prime)
    (he : x * y = C * (p : ℤ)) : x ∣ C ∨ y ∣ C := by
  have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn := pr.ne_zero
  rcases pr.dvd_or_dvd (show (p : ℤ) ∣ x * y by rw [he]; exact dvd_mul_left _ _) with h | h
  · obtain ⟨k, rfl⟩ := h
    right
    refine ⟨k, mul_right_cancel₀ hn ?_⟩
    rw [← he]
    ring
  · obtain ⟨k, rfl⟩ := h
    left
    refine ⟨k, mul_right_cancel₀ hn ?_⟩
    rw [← he]
    ring

private lemma forward {B : Mat} (hB : B.det ≠ 0)
    (all : ∀ n : ℕ, 0 < n → realizes B n) : coversPrimes B := by
  intro p hp
  obtain ⟨X, hg, hd⟩ := all p hp.pos
  have hn : B.det ^ 2 * (p : ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hB) (by exact_mod_cast hp.ne_zero)
  obtain ⟨ht, ht'⟩ := ambient hg hd
  obtain ⟨a, b, hab, hm⟩ := splitSim hn ht ht'
  rw [← mul_assoc] at hm
  refine ⟨a, b, smallFactor hp hm, hm, ?_⟩
  have he : B.adjugate * (leftQ a * rightQ b) * B = (4 * B.det ^ 2) • X := by
    rw [hab, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, sq, mul_assoc]
  intro i j
  rw [he]
  exact ⟨X i j, rfl⟩

private lemma toBasis {B P X : Mat} {n : ℕ} {c : ℤ} (hB : B.det ≠ 0) (hc : c ≠ 0)
    (ha : P * B = c • (B * X))
    (hg : Pᵀ * P = (c ^ 2 * (n : ℤ)) • (1 : Mat))
    (hd : P.det = (c ^ 2 * (n : ℤ)) ^ 2) : realizes B n := by
  refine ⟨X, ?_, ?_⟩
  · apply cancelScale (pow_ne_zero 2 hc)
    calc
      _ = (c • (B * X))ᵀ * (c • (B * X)) := by
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Pᵀ * P) * B := by
        rw [← ha]
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
  · have he := congrArg Matrix.det ha
    rw [Matrix.det_mul, hd, det_smul, Matrix.det_mul, Fintype.card_fin] at he
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hc) hB)
    linear_combination -he

private lemma fromPrime {B : Mat} (hB : B.det ≠ 0) (cover : coversPrimes B)
    (p : ℕ) (hp : p.Prime) : realizes B p := by
  obtain ⟨a, b, _, hm, hdiv⟩ := cover p hp
  let P := leftQ a * rightQ b
  choose x hx using (show ∀ i j, ∃ t : ℤ, (B.adjugate * P * B) i j =
      4 * B.det ^ 2 * t from hdiv)
  let X : Mat := Matrix.of x
  have he : B.adjugate * P * B = (4 * B.det ^ 2) • X := Matrix.ext hx
  have ha : P * B = (4 * B.det) • (B * X) := by
    apply cancelScale hB
    calc
      _ = B * (B.adjugate * P * B) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mul]
      _ = _ := by
        rw [he, Matrix.mul_smul, smul_smul, show 4 * B.det ^ 2 = B.det * (4 * B.det) by ring]
  have hm' : norm4 a * norm4 b = (4 * B.det) ^ 2 * (p : ℤ) := by rw [hm]; ring
  apply toBasis hB (mul_ne_zero (by norm_num) hB) ha
  · rw [← hm']
    exact productNorm _ _
  · dsimp only [P]
    rw [Matrix.det_mul, leftDet, rightDet, ← mul_pow, hm']

private lemma compose {B : Mat} {m n : ℕ} (hm : realizes B m) (hn : realizes B n) :
    realizes B (m * n) := by
  obtain ⟨X, hx, dx⟩ := hm
  obtain ⟨Y, hy, dy⟩ := hn
  refine ⟨X * Y, ?_, ?_⟩
  · calc
      _ = Yᵀ * (Xᵀ * (Bᵀ * B) * X) * Y := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hx, Matrix.mul_smul, Matrix.smul_mul, hy, smul_smul, Nat.cast_mul]
  · rw [Matrix.det_mul, dx, dy, Nat.cast_mul, mul_pow]

end FourLattice

open FourLattice

theorem OMA.solution : type_of% @OMA.S_mo_371731_c2.main := by
  intro B hB
  refine ⟨forward hB, fun cover => ?_⟩
  suffices h : ∀ n : ℕ, realizes B n from fun n _ => h n
  intro n
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, by simp, by simp⟩
  | one => exact ⟨1, by simp, by simp⟩
  | prime p hp => exact fromPrime hB cover p hp
  | mul m n hm hn => exact compose hm hn
