import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly

open scoped Matrix
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

noncomputable section

private abbrev X := Fin 10 → ℝ
private abbrev R6 := Fin 6 → ℝ
private abbrev V := Fin 15 → ℝ
private abbrev Blocks := Fin 10 → Matrix (Fin 15) (Fin 6) ℝ
private abbrev DataV := Fin 10 → Fin 10 → V

private def linB (B : Blocks) (y : X) := ∑ s, y s • B s
private def coeff (v : DataV) (y : X) (s : Fin 10) := ∑ a, y a • v a s
private def cols {m n : Type} (u : n → m → ℝ) := (Matrix.of u)ᵀ
private def sliceB (B : Blocks) (r : R6) := cols (fun s => B s *ᵥ r)
private def linW (v : DataV) (y : X) := cols (coeff v y)
private def rowY (y : X) : Matrix (Fin 1) (Fin 10) ℝ := Matrix.of fun _ => y

private def normedB (B : Blocks) : Prop :=
  ∀ y : X, (linB B y)ᵀ * linB B y = (y ⬝ᵥ y) • 1

private def defect {m n p : Type} [Fintype n] [Fintype p] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix m p ℝ) (q : ℝ) :=
  A * Aᵀ + L * Lᵀ - q • (1 : Matrix m m ℝ)

private def small (v : DataV) (y : X) :=
  defect (linW v y)ᵀ (rowY y)ᵀ (y ⬝ᵥ y)

section Basic
variable {m n : Type}

private theorem cols_mv [Fintype n] (u : n → m → ℝ) (x : n → ℝ) :
    cols u *ᵥ x = ∑ i, x i • u i := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem adj_mv [Fintype m] [Fintype n] (A : Matrix m n ℝ) (f : m → ℝ) (x : n → ℝ) :
    (Aᵀ *ᵥ f) ⬝ᵥ x = f ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem gram_mv [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_comm, ← Matrix.mulVec_mulVec, adj_mv]

private theorem preserve [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (h : Aᵀ * A = 1) (x z : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ z := by
  rw [← adj_mv, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem by_mv [Fintype n] [DecidableEq n] {A B : Matrix m n ℝ}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i

private theorem unit_scale [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, (c • x) ⬝ᵥ (c • x) = 1 := by
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun h => hx (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv_rev, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem basis_unit [Fintype n] [DecidableEq n] (i : n) :
    (Pi.single i 1 : n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp

private theorem slice_mv (B : Blocks) (r : R6) (x : X) :
    sliceB B r *ᵥ x = linB B x *ᵥ r := by
  simp only [sliceB, cols_mv, linB, Matrix.sum_mulVec, Matrix.smul_mulVec]

private theorem slice_iso {B : Blocks} (hb : normedB B) {r : R6} (hr : r ⬝ᵥ r = 1) :
    (sliceB B r)ᵀ * sliceB B r = 1 := by
  apply sub_eq_zero.mp
  refine sym_zero _ (by simp only [Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one]) fun x => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, gram_mv, slice_mv, ← gram_mv, hb x,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, hr, mul_one, sub_self]

private theorem linB_single (B : Blocks) (s : Fin 10) :
    linB B (Pi.single s 1) = B s := by
  unfold linB
  rw [Finset.sum_eq_single s] <;> simp +contextual

private theorem linB_add (B : Blocks) (x y : X) :
    linB B (x + y) = linB B x + linB B y := by
  simp only [linB, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem linB_sub (B : Blocks) (x y : X) :
    linB B (x - y) = linB B x - linB B y := by
  simp only [linB, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem linB_scale (B : Blocks) (c : ℝ) (x : X) :
    linB B (c • x) = c • linB B x := by
  simp only [linB, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem row_gram (y : X) : rowY y * (rowY y)ᵀ = (y ⬝ᵥ y) • 1 := by
  ext i j
  change y ⬝ᵥ y = ((y ⬝ᵥ y) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j
  rw [Subsingleton.elim i j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

private theorem row_quad (y x : X) :
    (rowY y *ᵥ x) ⬝ᵥ (rowY y *ᵥ x) = (x ⬝ᵥ y) ^ 2 := by
  rw [dotProduct_comm x y, pow_two]
  change (∑ _ : Fin 1, (y ⬝ᵥ x) * (y ⬝ᵥ x)) = _
  simp

private theorem skew_slice {B : Blocks} {w : Fin 10 → V}
    (hw : ∀ s t, (B s)ᵀ *ᵥ w t + (B t)ᵀ *ᵥ w s = 0) (r : R6) :
    (cols w)ᵀ * sliceB B r = -((sliceB B r)ᵀ * cols w) := by
  ext s t
  change w s ⬝ᵥ B t *ᵥ r = -((B s *ᵥ r) ⬝ᵥ w t)
  rw [dotProduct_comm (B s *ᵥ r), ← adj_mv, ← adj_mv]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_dotProduct, hw, zero_dotProduct])

private theorem cross_zero {B : Blocks} {w : Fin 10 → V} {y : X}
    (hw : ∀ s t, (B s)ᵀ *ᵥ w t + (B t)ᵀ *ᵥ w s = 0)
    (hy : cols w *ᵥ y = 0) : (cols w)ᵀ * linB B y = 0 := by
  apply by_mv
  intro r
  rw [← Matrix.mulVec_mulVec, ← slice_mv, Matrix.mulVec_mulVec, skew_slice hw,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, neg_zero, Matrix.zero_mulVec]

private theorem coeff_skew {B : Blocks} {v : DataV}
    (hv : ∀ a s t, (B s)ᵀ *ᵥ v a t + (B t)ᵀ *ᵥ v a s = 0)
    (y : X) (s t : Fin 10) :
    (B s)ᵀ *ᵥ coeff v y t + (B t)ᵀ *ᵥ coeff v y s = 0 := by
  simp only [coeff, Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib,
    ← smul_add, hv, smul_zero, Finset.sum_const_zero]

end Basic

section Trace
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

private theorem frob_nonneg (A : Matrix m n ℝ) : 0 ≤ (Aᵀ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem frob_zero (A : Matrix m n ℝ) (h : (Aᵀ * A).trace = 0) : A = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
  ext i j
  have pos : ∀ k ∈ (Finset.univ : Finset n), 0 ≤ ∑ l, A l k * A l k :=
    fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hj := (Finset.sum_eq_zero_iff_of_nonneg pos).1 h j (Finset.mem_univ _)
  have pos' : ∀ l ∈ (Finset.univ : Finset m), 0 ≤ A l j * A l j :=
    fun _ _ => mul_self_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg pos').1 hj i (Finset.mem_univ _)
  exact (mul_eq_zero.mp hi).elim id id

omit [Fintype m] in
private theorem defect_sym [DecidableEq m] (A : Matrix m n ℝ) (L : Matrix m p ℝ) (q : ℝ) :
    (defect A L q)ᵀ = defect A L q := by
  simp only [defect, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose]

private theorem defect_trace [DecidableEq m] [DecidableEq p]
    {A : Matrix m n ℝ} {L : Matrix m p ℝ} {q : ℝ}
    (ha : Aᵀ * L = 0) (hl : Lᵀ * L = q • 1) :
    (defect A L q * defect A L q).trace =
      (A * Aᵀ * (A * Aᵀ)).trace - 2 * q * (A * Aᵀ).trace +
        q ^ 2 * ((Fintype.card m : ℝ) - Fintype.card p) := by
  have ab : A * Aᵀ * (L * Lᵀ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ha, Matrix.zero_mul, Matrix.mul_zero]
  have ba : L * Lᵀ * (A * Aᵀ) = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose ab
  have bb : L * Lᵀ * (L * Lᵀ) = q • (L * Lᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hl, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have tr : (L * Lᵀ).trace = q * Fintype.card p := by
    rw [Matrix.trace_mul_comm, hl, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  unfold defect
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, ab, ba, bb]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
    Matrix.trace_one, tr, smul_eq_mul]
  ring

private theorem compression [DecidableEq n] {T : Matrix m m ℝ} {S : Matrix n n ℝ}
    {D : Matrix m n ℝ} (ht : Tᵀ = T) (hs : Sᵀ = S) (hd : Dᵀ * D = 1)
    (hc : Dᵀ * T * D = S) (he : (T * T).trace = (S * S).trace) :
    T = D * S * Dᵀ := by
  have h1 : (T * (D * S * Dᵀ)).trace = (S * S).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc]
  have h2 : (D * S * Dᵀ * (D * S * Dᵀ)).trace = (S * S).trace := by
    have h : Dᵀ * (D * S * Dᵀ) * D = S := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul,
        Matrix.mul_assoc, hd, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h]
  apply sub_eq_zero.mp
  apply frob_zero
  rw [Matrix.transpose_sub, ht, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hs, ← Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (D * S * Dᵀ) T, h1, h2, he, sub_self]

end Trace

-- The part of the block identity that is used below.
private def third (B : Blocks) (w : Fin 10 → V) (y : X) : Prop :=
  ∀ (r : R6) (f : V),
    let C := linB B y
    let n s := f ⬝ᵥ B s *ᵥ r
    let h := Cᵀ *ᵥ f
    let G := ∑ s, (w s ⬝ᵥ f) • ((B s)ᵀ *ᵥ f)
    let K := ∑ s, (n s • w s + (w s ⬝ᵥ f) • B s *ᵥ r)
    (f ⬝ᵥ C *ᵥ r) ^ 2 + G ⬝ᵥ G + K ⬝ᵥ K + (y ⬝ᵥ y) * ∑ s, n s ^ 2 -
      2 * ∑ s, n s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) -
      (r ⬝ᵥ r + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r)) +
      ∑ s, (((B s)ᵀ *ᵥ f) ⬝ᵥ h + (B s *ᵥ r) ⬝ᵥ C *ᵥ r) ^ 2 = 0

private theorem mixed {B : Blocks} {w : Fin 10 → V} {y : X} {r : R6}
    (e : third B w y) (hr : r ⬝ᵥ r = 1)
    (hd : (sliceB B r)ᵀ * sliceB B r = 1)
    (hw : ∀ s t, (B s)ᵀ *ᵥ w t + (B t)ᵀ *ᵥ w s = 0)
    (x : X) :
    let D := sliceB B r
    let W := cols w
    let f := D *ᵥ x
    let h := (linB B y)ᵀ *ᵥ f
    let u := Wᵀ *ᵥ f
    (W *ᵥ x) ⬝ᵥ (W *ᵥ x) - u ⬝ᵥ u + (x ⬝ᵥ y) ^ 2 = h ⬝ᵥ h := by
  intro D W f h u
  let C := linB B y
  have n : ∀ s, f ⬝ᵥ B s *ᵥ r = x s := by
    intro s
    rw [dotProduct_comm]
    change (Dᵀ *ᵥ (D *ᵥ x)) s = x s
    rw [Matrix.mulVec_mulVec, show Dᵀ * D = 1 from hd, Matrix.one_mulVec]
  have b : ∀ s, (B s *ᵥ r) ⬝ᵥ C *ᵥ r = y s := by
    intro s
    change (Dᵀ *ᵥ (linB B y *ᵥ r)) s = y s
    rw [← slice_mv, Matrix.mulVec_mulVec, show Dᵀ * sliceB B r = 1 from hd, Matrix.one_mulVec]
  have ff : f ⬝ᵥ f = x ⬝ᵥ x := preserve hd x x
  have fy : f ⬝ᵥ C *ᵥ r = x ⬝ᵥ y := by
    unfold C
    rw [← slice_mv]
    exact preserve hd x y
  have sumC : ∀ (z : X) (a : R6), ∑ s, z s * ((B s *ᵥ a) ⬝ᵥ C *ᵥ h) =
      (sliceB B a *ᵥ z) ⬝ᵥ C *ᵥ h := by
    intro z a
    simp only [sliceB, cols_mv, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have nh : ∑ s, x s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) = h ⬝ᵥ h := by
    rw [sumC, ← adj_mv]
  have yh : ∑ s, y s * (((B s)ᵀ *ᵥ f) ⬝ᵥ h) = h ⬝ᵥ h := by
    have a : f ⬝ᵥ C *ᵥ h = h ⬝ᵥ h := (adj_mv C f h).symm
    rw [← a, show C = ∑ s, y s • B s from rfl]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, adj_mv]
  have sq : ∑ s, (((B s)ᵀ *ᵥ f) ⬝ᵥ h + y s) ^ 2 =
      (∑ s, (((B s)ᵀ *ᵥ f) ⬝ᵥ h) ^ 2) + 2 * (h ⬝ᵥ h) + y ⬝ᵥ y := by
    rw [← yh, Finset.mul_sum]
    unfold dotProduct
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ku : ∑ s, (x s • w s + (w s ⬝ᵥ f) • B s *ᵥ r) = W *ᵥ x + D *ᵥ u := by
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (cols_mv w x).symm (cols_mv (fun s => B s *ᵥ r) u).symm
  have uw : Dᵀ *ᵥ (W *ᵥ x) = -u := by
    have a : Wᵀ * D = -(Dᵀ * W) := skew_slice hw r
    change _ = -(Wᵀ *ᵥ (D *ᵥ x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, a, Matrix.neg_mulVec, neg_neg]
  have kk : (W *ᵥ x + D *ᵥ u) ⬝ᵥ (W *ᵥ x + D *ᵥ u) =
      (W *ᵥ x) ⬝ᵥ (W *ᵥ x) - u ⬝ᵥ u := by
    have du : (D *ᵥ u) ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ u := preserve hd u u
    rw [add_dotProduct, dotProduct_add, dotProduct_add, du, dotProduct_comm (D *ᵥ u),
      ← adj_mv D, uw, neg_dotProduct]
    ring
  let G := ∑ s, (w s ⬝ᵥ f) • ((B s)ᵀ *ᵥ f)
  have idn : ∀ a : R6,
      (f ⬝ᵥ C *ᵥ a) ^ 2 + G ⬝ᵥ G +
      (∑ s, ((f ⬝ᵥ B s *ᵥ a) • w s + (w s ⬝ᵥ f) • B s *ᵥ a)) ⬝ᵥ
        (∑ s, ((f ⬝ᵥ B s *ᵥ a) • w s + (w s ⬝ᵥ f) • B s *ᵥ a)) +
      (y ⬝ᵥ y) * ∑ s, (f ⬝ᵥ B s *ᵥ a) ^ 2 -
      2 * ∑ s, (f ⬝ᵥ B s *ᵥ a) * ((B s *ᵥ a) ⬝ᵥ C *ᵥ h) -
      (a ⬝ᵥ a + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (a ⬝ᵥ a)) +
      ∑ s, (((B s)ᵀ *ᵥ f) ⬝ᵥ h + (B s *ᵥ a) ⬝ᵥ C *ᵥ a) ^ 2 = 0 :=
    fun a => e a f
  have ex := idn r
  have ez := idn 0
  have xx : ∑ s, x s ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, pow_two]
  simp only [n, b, fy, ku, kk, xx, nh, sq, ff, hr] at ex
  simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, zero_smul,
    smul_zero, zero_add, add_zero, mul_zero, Finset.sum_const_zero,
    sub_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, ff] at ez
  linear_combination ex - ez

private theorem intertwine {B : Blocks} {v : DataV}
    (hb : normedB B) (hv : ∀ a s t, (B s)ᵀ *ᵥ v a t + (B t)ᵀ *ᵥ v a s = 0)
    (e : ∀ y, third B (coeff v y) y) (alt : ∀ y, linW v y *ᵥ y = 0)
    (y : X) :
    let T := defect (linW v y) (linB B y) (y ⬝ᵥ y)
    T * linB B y = 0 ∧
    ∀ r : R6, r ⬝ᵥ r = 1 → T = sliceB B r * small v y * (sliceB B r)ᵀ := by
  let W := linW v y
  let C := linB B y
  let Y := rowY y
  let q := y ⬝ᵥ y
  intro T
  have wc : Wᵀ * C = 0 := cross_zero (coeff_skew hv y) (alt y)
  have cc : Cᵀ * C = q • 1 := hb y
  have wy : (Wᵀ)ᵀ * Yᵀ = 0 := by
    rw [Matrix.transpose_transpose]
    ext i j
    exact congrFun (alt y) i
  have yy : (Yᵀ)ᵀ * Yᵀ = q • 1 := by rw [Matrix.transpose_transpose]; exact row_gram y
  constructor
  · change (W * Wᵀ + C * Cᵀ - q • 1) * C = 0
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, wc, Matrix.mul_zero,
      zero_add, Matrix.mul_assoc, cc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, sub_self]
  intro r hr
  let D := sliceB B r
  have dd : Dᵀ * D = 1 := slice_iso hb hr
  have ht : Tᵀ = T := defect_sym W C q
  have hs : (small v y)ᵀ = small v y := defect_sym Wᵀ Yᵀ q
  refine compression ht hs dd ?_ ?_
  · apply sub_eq_zero.mp
    refine sym_zero _ ?_ fun x => ?_
    · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ht, hs, ← Matrix.mul_assoc]
    · change x ⬝ᵥ (Dᵀ * T * D - small v y) *ᵥ x = 0
      have a : x ⬝ᵥ (Dᵀ * T * D) *ᵥ x = (D *ᵥ x) ⬝ᵥ T *ᵥ (D *ᵥ x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_comm, adj_mv, dotProduct_comm]
      have g : ∀ (f : V), f ⬝ᵥ T *ᵥ f = (Wᵀ *ᵥ f) ⬝ᵥ (Wᵀ *ᵥ f) +
          (Cᵀ *ᵥ f) ⬝ᵥ (Cᵀ *ᵥ f) - q * (f ⬝ᵥ f) := by
        intro f
        change f ⬝ᵥ (W * Wᵀ + C * Cᵀ - q • 1) *ᵥ f = _
        rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← adj_mv W, ← adj_mv C,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have b : x ⬝ᵥ small v y *ᵥ x =
          (W *ᵥ x) ⬝ᵥ (W *ᵥ x) + (x ⬝ᵥ y) ^ 2 - q * (x ⬝ᵥ x) := by
        change x ⬝ᵥ (Wᵀ * (Wᵀ)ᵀ + Yᵀ * (Yᵀ)ᵀ - q • 1) *ᵥ x = _
        rw [Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.sub_mulVec,
          Matrix.add_mulVec, dotProduct_sub, dotProduct_add, gram_mv, gram_mv,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        rw [show Y = rowY y from rfl, row_quad]
      rw [Matrix.sub_mulVec, dotProduct_sub, a, g, b, preserve dd]
      have k : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) - (Wᵀ *ᵥ (D *ᵥ x)) ⬝ᵥ (Wᵀ *ᵥ (D *ᵥ x)) +
          (x ⬝ᵥ y) ^ 2 = (Cᵀ *ᵥ (D *ᵥ x)) ⬝ᵥ (Cᵀ *ᵥ (D *ᵥ x)) :=
        mixed (e y) hr dd (coeff_skew hv y) x
      linear_combination -k
  · have rot : (W * Wᵀ * (W * Wᵀ)).trace = (Wᵀ * W * (Wᵀ * W)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change (defect W C q * defect W C q).trace = (defect Wᵀ Yᵀ q * defect Wᵀ Yᵀ q).trace
    rw [defect_trace wc cc, defect_trace wy yy, Matrix.transpose_transpose,
      rot, Matrix.trace_mul_comm W Wᵀ]
    norm_num

-- Construct the projector onto the intersection by adjoining one residual
-- direction at a time. Its trace cannot exceed that of any slice projector.
private abbrev EndV := Matrix (Fin 15) (Fin 15) ℝ
private def projD (B : Blocks) (r : R6) :=
  sliceB B r * (sliceB B r)ᵀ

private def common (B : Blocks) (z : V) : Prop :=
  ∀ r : R6, r ⬝ᵥ r = 1 → projD B r *ᵥ z = z

private theorem projection_nonneg {A : EndV} (ha : Aᵀ = A) (hh : A * A = A) :
    0 ≤ A.trace := by
  have h := frob_nonneg A
  rwa [ha, hh] at h

private theorem proj_bound {B : Blocks} (hb : normedB B) {P : EndV}
    (hp : Pᵀ = P) (hpp : P * P = P)
    (hd : ∀ r : R6, r ⬝ᵥ r = 1 → projD B r * P = P) : P.trace ≤ 10 := by
  let r : R6 := Pi.single 0 1
  let A := projD B r
  have hr : r ⬝ᵥ r = 1 := basis_unit _
  have ha : Aᵀ = A := by simp only [A, projD, Matrix.transpose_mul, Matrix.transpose_transpose]
  have aa : A * A = A := by
    unfold A projD
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sliceB B r)ᵀ, slice_iso hb hr,
      Matrix.one_mul]
  have ap : A * P = P := hd r hr
  have pa : P * A = P := by
    simpa only [Matrix.transpose_mul, ha, hp] using congrArg Matrix.transpose ap
  have tr : A.trace = 10 := by
    unfold A projD
    rw [Matrix.trace_mul_comm, slice_iso hb hr, Matrix.trace_one]
    norm_num
  have h := projection_nonneg (A := A - P) (by rw [Matrix.transpose_sub, ha, hp])
    (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, aa, ap, pa, hpp, sub_self, sub_zero])
  rwa [Matrix.trace_sub, tr, sub_nonneg] at h

private theorem common_projector {B : Blocks} (hb : normedB B) :
    ∃ P : EndV, Pᵀ = P ∧ P * P = P ∧ P.trace ≤ 10 ∧
      (∀ r : R6, r ⬝ᵥ r = 1 → projD B r * P = P) ∧
      ∀ z, common B z → P *ᵥ z = z := by
  by_contra no
  have build : ∀ k : ℕ, ∃ P : EndV, Pᵀ = P ∧ P * P = P ∧
      (∀ r : R6, r ⬝ᵥ r = 1 → projD B r * P = P) ∧ P.trace = k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨P, hp, pp, dp, tr⟩ := ih
      have bad : ¬ ∀ z, common B z → P *ᵥ z = z :=
        fun h => no ⟨P, hp, pp, proj_bound hb hp pp dp, dp, h⟩
      push Not at bad
      obtain ⟨z, hz, hn⟩ := bad
      obtain ⟨c, hc⟩ := unit_scale (sub_ne_zero.mpr (Ne.symm hn))
      let u := c • (z - P *ᵥ z)
      have pu : P *ᵥ u = 0 := by
        unfold u
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, pp, sub_self, smul_zero]
      have hu : common B u := by
        intro r hr
        unfold u
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hz r hr, Matrix.mulVec_mulVec, dp r hr]
      let L : Matrix (Fin 15) (Fin 1) ℝ := cols fun _ => u
      have ll : Lᵀ * L = 1 := by
        ext i j
        rw [Subsingleton.elim i j, Matrix.one_apply_eq]
        exact hc
      have pl : P * L = 0 := by ext i j; exact congrFun pu i
      have dl : ∀ r : R6, r ⬝ᵥ r = 1 → projD B r * L = L := by
        intro r hr
        ext i j
        exact congrFun (hu r hr) i
      have lp : Lᵀ * P = 0 := by
        simpa only [Matrix.transpose_mul, hp, Matrix.transpose_zero] using congrArg Matrix.transpose pl
      refine ⟨P + L * Lᵀ, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hp]
      · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, pp, ← Matrix.mul_assoc P,
          pl, Matrix.zero_mul, Matrix.mul_assoc L Lᵀ P, lp, Matrix.mul_zero,
          Matrix.mul_assoc L Lᵀ, ← Matrix.mul_assoc Lᵀ, ll, Matrix.one_mul, add_zero, zero_add]
      · intro r hr
        rw [Matrix.mul_add, dp r hr, ← Matrix.mul_assoc, dl r hr]
      · rw [Matrix.trace_add, tr, Matrix.trace_mul_comm, ll, Matrix.trace_one]
        norm_num
  obtain ⟨P, hp, pp, dp, tr⟩ := build 11
  have h := proj_bound hb hp pp dp
  rw [tr] at h
  norm_num at h

-- Bessel's inequality for two perpendicular six-frames C and Z, with Z in U.
private theorem frame_bound {C Z : Matrix (Fin 15) (Fin 6) ℝ} {P : EndV}
    (hp : Pᵀ = P) (pp : P * P = P) (cc : Cᵀ * C = 1) (zz : Zᵀ * Z = 1)
    (cz : Cᵀ * Z = 0) (pz : P * Z = Z) :
    (Cᵀ * P * C).trace ≤ P.trace - 6 := by
  let A := Matrix.fromCols C Z
  have zc : Zᵀ * C = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose cz
  have aa : Aᵀ * A = 1 := by
    unfold A
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, cc, cz, zc, zz,
      Matrix.fromBlocks_one]
  let Q : EndV := 1 - A * Aᵀ
  have qq : Qᵀ * Q = Q := by
    unfold Q
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, aa, Matrix.one_mul,
      sub_self, sub_zero]
  have h := frob_nonneg (Q * P)
  rw [Matrix.transpose_mul, hp, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, qq,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pp] at h
  have decomp : A * Aᵀ = C * Cᵀ + Z * Zᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    exact Fintype.sum_sum_type (fun k => A i k * Aᵀ k j)
  have tr : (P * (Z * Zᵀ)).trace = 6 := by
    rw [← Matrix.mul_assoc, pz, Matrix.trace_mul_comm, zz, Matrix.trace_one]
    norm_num
  unfold Q at h
  rw [decomp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add, tr, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * C),
    ← Matrix.mul_assoc] at h
  linarith

private theorem small_parallelogram (v : DataV) (y w x : X) :
    small v (y + w) *ᵥ x + small v (y - w) *ᵥ x =
    (small v y *ᵥ x + small v y *ᵥ x) + (small v w *ᵥ x + small v w *ᵥ x) := by
  have wa : linW v (y + w) = linW v y + linW v w := by
    ext i j
    change (coeff v (y + w) j) i = (coeff v y j + coeff v w j) i
    simp only [coeff, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have ws : linW v (y - w) = linW v y - linW v w := by
    ext i j
    change (coeff v (y - w) j) i = (coeff v y j - coeff v w j) i
    simp only [coeff, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have ya : rowY (y + w) = rowY y + rowY w := rfl
  have ys : rowY (y - w) = rowY y - rowY w := rfl
  simp only [small, defect, Matrix.transpose_transpose, wa, ws, ya, ys,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, add_smul, sub_smul, Matrix.add_mulVec, Matrix.sub_mulVec]
  abel

-- Polarize along a witness direction. If the constant term vanishes, use
-- the odd part at ±1, or the quadratic term if the odd part vanishes too.
private theorem perturb {B : Blocks} {P : EndV} {F : X → X}
    (hp : ∀ y, P * linB B (F y) = linB B (F y))
    (hc : ∀ y, (linB B y)ᵀ * linB B (F y) = 0)
    (par : ∀ y w, F (y + w) + F (y - w) = (F y + F y) + (F w + F w))
    {w : X} (hw : F w ≠ 0) (y : X) :
    ∃ z : X, z ≠ 0 ∧ P * linB B z = linB B z ∧ (linB B y)ᵀ * linB B z = 0 := by
  by_cases hy : F y = 0
  · let a := F (y + w)
    let b := F (y - w)
    have h : a + b = F w + F w := by rw [show a + b = _ from par y w, hy, zero_add, zero_add]
    have ha := hc (y + w)
    have hb := hc (y - w)
    rw [linB_add, Matrix.transpose_add, Matrix.add_mul] at ha
    rw [linB_sub, Matrix.transpose_sub, Matrix.sub_mul] at hb
    have hz : (linB B w)ᵀ * linB B a + (linB B w)ᵀ * linB B b = 0 := by
      rw [← Matrix.mul_add, ← linB_add, h, linB_add, Matrix.mul_add, hc, zero_add]
    by_cases he : a = b
    · have hn : a ≠ 0 := by
        intro h0
        rw [← he, h0, zero_add] at h
        apply hw
        funext i
        change F w i = 0
        have hi := congrFun h i
        simp only [Pi.zero_apply, Pi.add_apply] at hi
        linarith
      refine ⟨a, hn, hp (y + w), ?_⟩
      change (linB B y)ᵀ * linB B a + (linB B w)ᵀ * linB B a = 0 at ha
      rw [← he] at hz
      ext i j
      have h1 := congrFun (congrFun ha i) j
      have h2 := congrFun (congrFun hz i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at h1 h2
      rw [Matrix.zero_apply]
      linarith
    · refine ⟨a - b, sub_ne_zero.mpr he, ?_, ?_⟩
      · rw [linB_sub, Matrix.mul_sub, show P * linB B a = _ from hp (y + w),
          show P * linB B b = _ from hp (y - w)]
      · rw [linB_sub, Matrix.mul_sub]
        change (linB B y)ᵀ * linB B a + (linB B w)ᵀ * linB B a = 0 at ha
        change (linB B y)ᵀ * linB B b - (linB B w)ᵀ * linB B b = 0 at hb
        rw [eq_neg_of_add_eq_zero_left ha, sub_eq_zero.mp hb, eq_neg_of_add_eq_zero_left hz,
          neg_neg, sub_self]
  · exact ⟨F y, hy, hp y, hc y⟩

private theorem frame_sum {B : Blocks} {P : EndV}
    (hd : ∀ r : R6, r ⬝ᵥ r = 1 → projD B r * P = P) :
    ∑ s, ((B s)ᵀ * P * B s).trace = 6 * P.trace := by
  have h : ∀ i : Fin 6, ∑ s, ((B s)ᵀ * P * B s) i i = P.trace := by
    intro i
    let D := sliceB B (Pi.single i 1)
    have de : ∀ j s, D j s = B s j i := by
      intro j s
      change (B s *ᵥ Pi.single i 1) j = _
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have tr : (Dᵀ * P * D).trace = P.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show D * Dᵀ * P = P from hd _ (basis_unit i)]
    rw [← tr]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, de]
  change (∑ s, ∑ i, ((B s)ᵀ * P * B s) i i) = 6 * P.trace
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private theorem vanish {B : Blocks} {v : DataV}
    (hb : normedB B) (hv : ∀ a s t, (B s)ᵀ *ᵥ v a t + (B t)ᵀ *ᵥ v a s = 0)
    (e : ∀ y, third B (coeff v y) y) (alt : ∀ y, linW v y *ᵥ y = 0)
    (w : X) : small v w = 0 := by
  apply by_mv
  intro x
  rw [Matrix.zero_mulVec]
  by_contra hw
  obtain ⟨P, hp, pp, bd, pd, fixP⟩ := common_projector hb
  let F := fun y => small v y *ᵥ x
  have im : ∀ y, P * linB B (F y) = linB B (F y) ∧
      (linB B y)ᵀ * linB B (F y) = 0 := by
    intro y
    let T := defect (linW v y) (linB B y) (y ⬝ᵥ y)
    obtain ⟨tc, td⟩ := intertwine hb hv e alt y
    have ct : (linB B y)ᵀ * T = 0 := by
      have ht : Tᵀ = T := defect_sym (linW v y) (linB B y) (y ⬝ᵥ y)
      rw [← ht, ← Matrix.transpose_mul, show T * linB B y = 0 from tc, Matrix.transpose_zero]
    have entry : ∀ i : Fin 6, linB B (F y) *ᵥ Pi.single i 1 =
        T *ᵥ (sliceB B (Pi.single i 1) *ᵥ x) := by
      intro i
      symm
      rw [← slice_mv, Matrix.mulVec_mulVec, show T = _ from td _ (basis_unit i),
        Matrix.mul_assoc _ _ (sliceB B (Pi.single i 1)), slice_iso hb (basis_unit i),
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have pt : ∀ z, P *ᵥ (T *ᵥ z) = T *ᵥ z := by
      intro z
      apply fixP
      intro r hr
      have t : T = sliceB B r * small v y * (sliceB B r)ᵀ := td r hr
      rw [Matrix.mulVec_mulVec, t]
      unfold projD
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (sliceB B r)ᵀ,
        slice_iso hb hr, Matrix.mul_one]
    constructor
    · ext j i
      have a := pt (sliceB B (Pi.single i 1) *ᵥ x)
      rw [← entry, Matrix.mulVec_mulVec] at a
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun a j
    · ext j i
      have a := congrArg (fun M : Matrix (Fin 6) (Fin 15) ℝ =>
        M *ᵥ (sliceB B (Pi.single i 1) *ᵥ x)) ct
      change ((linB B y)ᵀ * T) *ᵥ (sliceB B (Pi.single i 1) *ᵥ x) =
        (0 : Matrix (Fin 6) (Fin 15) ℝ) *ᵥ (sliceB B (Pi.single i 1) *ᵥ x) at a
      rw [← Matrix.mulVec_mulVec, ← entry, Matrix.mulVec_mulVec, Matrix.zero_mulVec] at a
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
        using congrFun a j
  have boundC : ∀ s, ((B s)ᵀ * P * B s).trace ≤ P.trace - 6 := by
    intro s
    obtain ⟨z, hn, pz, cz⟩ := perturb (B := B) (P := P) (F := F)
      (fun y => (im y).1) (fun y => (im y).2) (fun y t => small_parallelogram v y t x)
      (w := w) hw (Pi.single s 1)
    obtain ⟨c, hc⟩ := unit_scale hn
    have cc := hb (Pi.single s 1)
    rw [basis_unit, one_smul, linB_single] at cc
    have zz := hb (c • z)
    rw [hc, one_smul] at zz
    rw [linB_single] at cz
    refine frame_bound hp pp cc zz ?_ ?_
    · rw [linB_scale, Matrix.mul_smul, cz, smul_zero]
    · rw [linB_scale, Matrix.mul_smul, pz]
  have total := Finset.sum_le_sum (s := Finset.univ) fun s _ => boundC s
  rw [frame_sum pd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  norm_num at total
  linarith

-- Clifford words. The two signs count crossings with a new letter, and
-- crossings plus the transpose signs in a reversal, respectively.
private def paritySign : ℕ → ℝ
  | 0 => 1
  | k + 1 => -paritySign k

private def reversal : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(paritySign k * reversal k)

private theorem parity_ne (k : ℕ) : paritySign k ≠ 0 := by
  induction k with
  | zero => simp [paritySign]
  | succ k ih => exact neg_ne_zero.mpr ih

private theorem parity_sq (k : ℕ) : paritySign k * paritySign k = 1 := by
  induction k with
  | zero => simp [paritySign]
  | succ k ih => rw [paritySign, neg_mul_neg, ih]

private abbrev Letters := Finset (Fin 8)

private def signAt (s : Letters) (i : Fin 9) : ℝ :=
  if i ∈ s.image Fin.castSucc then -paritySign s.card else paritySign s.card

private theorem sign_first (s : Letters) (j : Fin 8) :
    signAt s j.castSucc = if j ∈ s then -paritySign s.card else paritySign s.card := by
  unfold signAt
  simp only [show j.castSucc ∈ s.image Fin.castSucc ↔ j ∈ s by simp [Finset.mem_image]]

private theorem sign_last (s : Letters) : signAt s (Fin.last 8) = paritySign s.card := by
  unfold signAt
  apply if_neg
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last j hj

private theorem sign_insert {s : Letters} {j : Fin 8} (hj : j ∉ s) (i : Fin 9) :
    signAt (insert j s) i = if i = j.castSucc then signAt s i else -signAt s i := by
  by_cases h : i = j.castSucc
  · subst i
    rw [if_pos rfl, sign_first, sign_first, Finset.card_insert_of_notMem hj, paritySign,
      if_pos (Finset.mem_insert_self _ _), if_neg hj, neg_neg]
  · rw [if_neg h]
    unfold signAt
    rw [Finset.image_insert, Finset.card_insert_of_notMem hj, paritySign]
    simp only [Finset.mem_insert, h, false_or]
    split <;> rfl

private theorem signs_injective {s t : Letters} (h : ∀ i, signAt s i = signAt t i) : s = t := by
  have a := h (Fin.last 8)
  rw [sign_last, sign_last] at a
  ext j
  have b := h j.castSucc
  rw [sign_first, sign_first, a] at b
  have hn := parity_ne t.card
  constructor
  · intro hs
    by_contra ht
    rw [if_pos hs, if_neg ht] at b
    apply hn
    linarith
  · intro ht
    by_contra hs
    rw [if_neg hs, if_pos ht] at b
    apply hn
    linarith

section Clifford
variable {N : Type} [Fintype N] [DecidableEq N]

private def wordSpec (J : Fin 9 → Matrix N N ℝ) (s : Letters) (A : Matrix N N ℝ) : Prop :=
  Aᵀ * A = 1 ∧ Aᵀ = reversal s.card • A ∧
  ∀ i, J i * A = signAt s i • (A * J i)

private theorem word_step {J : Fin 9 → Matrix N N ℝ}
    (orth : ∀ i, (J i)ᵀ * J i = 1) (sk : ∀ i, (J i)ᵀ = -J i)
    (anti : ∀ i j, i ≠ j → J i * J j = -(J j * J i))
    {s : Letters} {A : Matrix N N ℝ} (ha : wordSpec J s A) {j : Fin 8} (hj : j ∉ s) :
    wordSpec J (insert j s) (J j.castSucc * A) := by
  obtain ⟨aa, atp, ac⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J j.castSucc)ᵀ,
      orth, Matrix.one_mul, aa]
  · have a := ac j.castSucc
    rw [sign_first, if_neg hj] at a
    rw [Matrix.transpose_mul, atp, sk, Matrix.smul_mul, Matrix.mul_neg,
      Finset.card_insert_of_notMem hj, reversal, a, smul_smul, neg_mul,
      mul_comm (paritySign s.card) (reversal s.card), mul_assoc, parity_sq, mul_one,
      smul_neg, neg_smul]
  · intro i
    rw [sign_insert hj, ← Matrix.mul_assoc]
    by_cases h : i = j.castSucc
    · rw [if_pos h, h, Matrix.mul_assoc, Matrix.mul_assoc, ac, Matrix.mul_smul]
    · rw [if_neg h, anti _ _ h, Matrix.neg_mul, Matrix.mul_assoc, ac,
        Matrix.mul_smul, Matrix.mul_assoc, neg_smul]

private theorem words_exist {J : Fin 9 → Matrix N N ℝ}
    (orth : ∀ i, (J i)ᵀ * J i = 1) (sk : ∀ i, (J i)ᵀ = -J i)
    (anti : ∀ i j, i ≠ j → J i * J j = -(J j * J i)) (s : Letters) :
    ∃ A, wordSpec J s A := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let j := s.min' h
      have hj : j ∈ s := s.min'_mem h
      obtain ⟨A, ha⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
      have a := word_step orth sk anti ha (j := j) (by simp)
      rw [Finset.insert_erase hj] at a
      exact ⟨_, a⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨1, by simp [wordSpec, reversal, signAt, paritySign]⟩

private theorem trace_sign {G A B : Matrix N N ℝ} {a b : ℝ}
    (hg : Gᵀ * G = 1) (sg : Gᵀ = -G)
    (ha : G * A = a • (A * G)) (hb : G * B = b • (B * G))
    (ht : (Aᵀ * B).trace ≠ 0) : a = b := by
  have gg : G * Gᵀ = 1 := mul_eq_one_comm.1 hg
  have ta : Aᵀ * Gᵀ = a • (Gᵀ * Aᵀ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul] using congrArg Matrix.transpose ha
  have tb : Gᵀ * B = b • (B * Gᵀ) := by
    rw [sg, Matrix.neg_mul, hb, Matrix.mul_neg, smul_neg]
  have e1 : (Aᵀ * Gᵀ * B * G).trace = a * (Aᵀ * B).trace := by
    rw [ta, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, gg, Matrix.one_mul, smul_eq_mul]
  have e2 : (Aᵀ * Gᵀ * B * G).trace = b * (Aᵀ * B).trace := by
    rw [Matrix.mul_assoc Aᵀ, tb, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc, hg, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  exact mul_right_cancel₀ ht (e1.symm.trans e2)

private theorem word_pair {J : Fin 9 → Matrix N N ℝ}
    (dim : Fintype.card N = 16) (orth : ∀ i, (J i)ᵀ * J i = 1)
    (sk : ∀ i, (J i)ᵀ = -J i) {W : Letters → Matrix N N ℝ}
    (hw : ∀ s, wordSpec J s (W s)) (s t : Letters) :
    ((W s)ᵀ * W t).trace = 16 * (if s = t then 1 else 0) := by
  by_cases h : s = t
  · subst t
    rw [(hw s).1, Matrix.trace_one, dim, if_pos rfl]
    norm_num
  · rw [if_neg h, mul_zero]
    by_contra hn
    exact h (signs_injective fun i => trace_sign (orth i) (sk i) ((hw s).2.2 i) ((hw t).2.2 i) hn)

private theorem last_pair {J : Fin 9 → Matrix N N ℝ}
    (orth : ∀ i, (J i)ᵀ * J i = 1) (sk : ∀ i, (J i)ᵀ = -J i)
    (anti : ∀ i j, i ≠ j → J i * J j = -(J j * J i))
    {s : Letters} {A : Matrix N N ℝ} (ha : wordSpec J s A) :
    (Aᵀ * J (Fin.last 8)).trace = 0 := by
  let k := Fin.last 8
  by_contra hn
  have h : signAt s k = 1 :=
    trace_sign (orth k) (sk k) (ha.2.2 k) (by rw [one_smul]) hn
  unfold k at h
  rw [sign_last] at h
  have full : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hj : signAt s j.castSucc = -1 :=
      trace_sign (orth j.castSucc) (sk j.castSucc) (ha.2.2 j.castSucc)
        (by rw [neg_one_smul]; exact anti _ _ (Fin.castSucc_ne_last j)) hn
    rw [sign_first, h] at hj
    by_contra hj'
    rw [if_neg hj'] at hj
    norm_num at hj
  -- Eight transpositions and 28 crossings give +1. The last skew
  -- factor commutes with the word, so the full product has sign -1.
  have rev : reversal s.card = 1 := by
    rw [full, Finset.card_univ, Fintype.card_fin]
    norm_num [reversal, paritySign]
  have sym := ha.2.1
  rw [rev, one_smul] at sym
  have tr := Matrix.trace_transpose (A * J k)
  rw [Matrix.transpose_mul, sk, sym, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.trace_mul_comm] at tr
  rw [sym] at hn
  exact hn (by change (A * J k).trace = 0; linarith)

omit [DecidableEq N] in
private theorem words_span (dim : Fintype.card N = 16) (W : Letters → Matrix N N ℝ)
    (h : ∀ s t, ((W s)ᵀ * W t).trace = 16 * (if s = t then 1 else 0)) :
    Submodule.span ℝ (Set.range W) = ⊤ := by
  classical
  have li : LinearIndependent ℝ W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have a := congrArg (fun A : Matrix N N ℝ => ((W s)ᵀ * A).trace) hc
    change ((W s)ᵀ * ∑ t, c t • W t).trace = ((W s)ᵀ * 0).trace at a
    rw [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_zero, Matrix.trace_zero] at a
    rw [Finset.sum_eq_single s] at a
    · rw [Matrix.mul_smul, Matrix.trace_smul, h, if_pos rfl, smul_eq_mul] at a
      linarith
    · intro t _ ht
      rw [Matrix.mul_smul, Matrix.trace_smul, h, if_neg (Ne.symm ht), mul_zero, smul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  apply li.span_eq_top_of_card_eq_finrank
  let flat : Matrix N N ℝ ≃ₗ[ℝ] (N × N → ℝ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [flat.finrank_eq, Module.finrank_pi, Fintype.card_prod, dim]
  change Fintype.card (Finset (Fin 8)) = 16 * 16
  norm_num [Fintype.card_finset]

private theorem clifford_impossible (dim : Fintype.card N = 16)
    (J : Fin 9 → Matrix N N ℝ) (orth : ∀ i, (J i)ᵀ * J i = 1)
    (sk : ∀ i, (J i)ᵀ = -J i) (anti : ∀ i j, i ≠ j → J i * J j = -(J j * J i)) :
    False := by
  choose W hw using words_exist orth sk anti
  have spanW := words_span dim W (word_pair dim orth sk hw)
  let K := J (Fin.last 8)
  have mem : K ∈ Submodule.span ℝ (Set.range W) := by simp [spanW]
  have aux : ∀ A ∈ Submodule.span ℝ (Set.range W), (Aᵀ * K).trace = 0 := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A h =>
      obtain ⟨s, rfl⟩ := h
      exact last_pair orth sk anti (hw s)
    | zero => rw [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
    | add A B _ _ ha hb =>
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, ha, hb, zero_add]
    | smul c A _ ha =>
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, ha, smul_zero]
  have zero := aux K mem
  rw [show Kᵀ * K = 1 from orth _, Matrix.trace_one, dim] at zero
  norm_num at zero

end Clifford

-- The two index types both have sixteen elements. Keeping the summands
-- visible makes the four blocks of the Gram matrix explicit.
private abbrev Src := Fin 6 ⊕ Fin 10
private abbrev Dst := Fin 15 ⊕ Fin 1

private def productM (B : Blocks) (v : DataV) (y : X) : Matrix Dst Src ℝ :=
  Matrix.fromBlocks (linB B y) (linW v y) 0 (rowY y)

private theorem product_add (B : Blocks) (v : DataV) (y z : X) :
    productM B v (y + z) = productM B v y + productM B v z := by
  have wa : linW v (y + z) = linW v y + linW v z := by
    ext i j
    change (coeff v (y + z) j) i = (coeff v y j + coeff v z j) i
    simp only [coeff, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  ext (i | i) (j | j)
  · exact congrFun (congrFun (linB_add B y z) i) j
  · exact congrFun (congrFun wa i) j
  · change (0 : ℝ) = 0 + 0
    rw [zero_add]
  · rfl

private theorem product_gram {B : Blocks} {v : DataV} (hb : normedB B)
    (hv : ∀ a s t, (B s)ᵀ *ᵥ v a t + (B t)ᵀ *ᵥ v a s = 0)
    (alt : ∀ y, linW v y *ᵥ y = 0) (hs : ∀ y, small v y = 0)
    (y : X) : (productM B v y)ᵀ * productM B v y = (y ⬝ᵥ y) • 1 := by
  have wc : (linW v y)ᵀ * linB B y = 0 := cross_zero (coeff_skew hv y) (alt y)
  have cw : (linB B y)ᵀ * linW v y = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose wc
  have ww : (linW v y)ᵀ * linW v y + (rowY y)ᵀ * rowY y = (y ⬝ᵥ y) • 1 := by
    have h := hs y
    unfold small defect at h
    rwa [Matrix.transpose_transpose, Matrix.transpose_transpose, sub_eq_zero] at h
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [productM, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hb y) i) j
    | inr j =>
      simpa [productM, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun cw i) j
  | inr i =>
    cases j with
    | inl j =>
      simpa [productM, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun wc i) j
    | inr j =>
      simpa [productM, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun ww i) j

private theorem no_product (M : X → Matrix (Fin 16) (Fin 16) ℝ)
    (ma : ∀ y z, M (y + z) = M y + M z)
    (mg : ∀ y, (M y)ᵀ * M y = (y ⬝ᵥ y) • 1) : False := by
  let E := fun i : Fin 10 => M (Pi.single i 1)
  have ee : ∀ i, (E i)ᵀ * E i = 1 := by
    intro i
    unfold E
    rw [mg, basis_unit, one_smul]
  have cross : ∀ i j, i ≠ j → (E i)ᵀ * E j + (E j)ᵀ * E i = 0 := by
    intro i j hij
    have a := mg (Pi.single i 1 + Pi.single j 1)
    rw [ma, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      mg, mg, add_dotProduct, dotProduct_add, dotProduct_add] at a
    have ij : (Pi.single i 1 : X) ⬝ᵥ Pi.single j 1 = 0 := by
      unfold dotProduct
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · subst k
        rw [Pi.single_eq_of_ne hij, mul_zero]
      · rw [Pi.single_eq_of_ne hki, zero_mul]
    rw [ij, dotProduct_comm (Pi.single j 1) (Pi.single i 1), ij, add_zero, zero_add,
      add_smul] at a
    unfold E
    ext p q
    have b := congrFun (congrFun a p) q
    simp only [Matrix.add_apply, Matrix.zero_apply] at b ⊢
    linarith
  have e0 : E 0 * (E 0)ᵀ = 1 := mul_eq_one_comm.1 (ee 0)
  let J := fun i : Fin 9 => (E 0)ᵀ * E i.succ
  have pair : ∀ i j, (J i)ᵀ * J j = (E i.succ)ᵀ * E j.succ := by
    intro i j
    unfold J
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (E 0), e0, Matrix.one_mul]
  have orth : ∀ i, (J i)ᵀ * J i = 1 := fun i => (pair i i).trans (ee _)
  have sk : ∀ i, (J i)ᵀ = -J i := by
    intro i
    unfold J
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (cross _ _ (Fin.succ_ne_zero i))
  have sq : ∀ i, J i * J i = -1 := by
    intro i
    have a := orth i
    rw [sk, Matrix.neg_mul] at a
    rw [← a, neg_neg]
  have anti : ∀ i j, i ≠ j → J i * J j = -(J j * J i) := by
    intro i j hij
    have h := cross i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    rw [← pair, ← pair, sk, sk, Matrix.neg_mul, Matrix.neg_mul, ← neg_add, neg_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine clifford_impossible (N := Fin 16) (Fintype.card_fin 16) J ?_ sk anti
  intro i
  rw [sk, Matrix.neg_mul, sq, neg_neg]

private theorem no_blocks (M : X → Matrix Dst Src ℝ)
    (ma : ∀ y z, M (y + z) = M y + M z)
    (mg : ∀ y, (M y)ᵀ * M y = (y ⬝ᵥ y) • 1) : False := by
  let e : Fin 16 ≃ Dst := (finSumFinEquiv (m := 15) (n := 1)).symm
  let d : Fin 16 ≃ Src := (finSumFinEquiv (m := 6) (n := 10)).symm
  let A := fun y => Matrix.of fun i j => M y (e i) (d j)
  refine no_product A ?_ ?_
  · intro y z
    ext i j
    exact congrFun (congrFun (ma y z) (e i)) (d j)
  · intro y
    ext i j
    calc
      ((A y)ᵀ * A y) i j = ((M y)ᵀ * M y) (d i) (d j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := by
        rw [mg, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        simp only [d.injective.eq_iff]

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨B, v, hb, hv, h, ha, _⟩
  have alt : ∀ y, linW v y *ᵥ y = 0 := by
    intro y
    rw [linW, cols_mv]
    exact ha y
  have e : ∀ y, third B (coeff v y) y := fun y r f => (h y r f).2.2.1
  exact no_blocks (productM B v) (product_add B v)
    (product_gram hb hv alt (vanish hb hv e alt))

end
