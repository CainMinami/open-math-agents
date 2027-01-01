import OMAStatements.S_mo_80340_c2

open Matrix OMA.S_mo_80340_c2

private theorem exactEntry {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (U : Matrix (Fin n) (Fin m) ℝ) {B : Matrix (Fin m) (Fin m) ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (i j : Fin n) :
    (A + U * B * U.transpose)⁻¹ i j = A⁻¹ i j - correction A U B i j := by
  have hs : (U.transpose * A⁻¹ * U).PosSemidef := by
    simpa using ha.inv.posSemidef.conjTranspose_mul_mul_same U
  rw [Matrix.add_mul_mul_inv_eq_sub A U B U.transpose ha.isUnit hb.isUnit
    (hb.inv.add_posSemidef hs).isUnit]
  rfl

private theorem sharp (x y ε : ℝ) (h : 0 ≤ ε) :
    IsGreatest (errors x y (x - y) ε) (ε * (|x| + |y|)) := by
  constructor
  · refine ⟨x + ε * |x|, y - ε * |y|, ?_, ?_, ?_⟩
    · simp [abs_mul, abs_of_nonneg h]
    · simp [abs_mul, abs_of_nonneg h]
    · rw [show x + ε * |x| - (y - ε * |y|) - (x - y) = ε * (|x| + |y|) by ring,
        abs_of_nonneg (by positivity : 0 ≤ ε * (|x| + |y|))]
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [show a - b - (x - y) = (a - x) - (b - y) by ring, mul_add]
    exact (abs_sub _ _).trans (add_le_add ha hb)

theorem OMA.solution : type_of% @OMA.S_mo_80340_c2.main := by
  constructor
  · intro n m A U B ha hb ε he i j
    rw [exactEntry U ha hb]
    exact sharp _ _ _ he
  intro t ht
  have hp : 0 < t := by linarith
  have ha : (D t).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    split <;> positivity
  have hb : (W t).PosDef := Matrix.PosDef.diagonal fun _ =>
    sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have hs : D t + sparseCol * W t * sparseCol.transpose = 1 := by
    ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [D, W, sparseCol, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        hi, hj, eq_comm]
  have hx := congrArg (fun M : Matrix (Fin 100) (Fin 100) ℝ => M 0 0)
    (Matrix.nonsing_inv_mul (D t) (Matrix.isUnit_iff_isUnit_det _ |>.mp ha.isUnit))
  change ((D t)⁻¹ * D t) 0 0 = (1 : Matrix (Fin 100) (Fin 100) ℝ) 0 0 at hx
  rw [show D t = diagonal (fun i : Fin 100 => if i = 0 then t⁻¹ else 1) from rfl,
    Matrix.mul_diagonal] at hx
  have hv : (D t)⁻¹ 0 0 = t := by
    change (D t)⁻¹ 0 0 * (if (0 : Fin 100) = 0 then t⁻¹ else 1) = _ at hx
    simp only [if_true, Matrix.one_apply_eq] at hx
    exact (mul_inv_eq_one₀ hp.ne').mp hx
  have hc := exactEntry sparseCol ha hb 0 0
  rw [hs, inv_one, Matrix.one_apply_eq, hv] at hc
  have hy : correction (D t) sparseCol (W t) 0 0 = t - 1 := by linarith
  refine ⟨ha, hb, hs, hv, hy, ?_⟩
  rw [hv, hy, add_mul, inv_mul_cancel₀ (sub_pos.mpr ht).ne']
  ring
