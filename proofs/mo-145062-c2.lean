import OMAStatements.S_mo_145062_c2

open Polynomial Matrix Finset OMA.S_mo_145062_c2

noncomputable section

namespace CarlemanProof

variable {n : ℕ} {R : Type} [CommRing R]

/- 对每一列分别求导，再用 Cramer 公式合并为迹。 -/
private theorem jacobi (M : Matrix (Fin n) (Fin n) R[X]) :
    derivative M.det = (M.adjugate * M.map derivative).trace := by
  have hc (i : Fin n) :
      (M.adjugate * M.map derivative) i i =
        (M.updateCol i (fun j => derivative (M j i))).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [trace, det_apply', map_sum]
  simp only [diag_apply, hc, det_apply', derivative_mul, derivative_intCast, zero_mul,
    zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ (fun j =>
    (M.updateCol i (fun k => derivative (M k i))) (σ j) j) (mem_univ i)]
  rw [updateCol_apply, if_pos rfl]
  congr 1
  exact prod_congr rfl fun j hj => by rw [updateCol_apply, if_neg (mem_erase.mp hj).1]

private def pencil (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R[X] :=
  1 - (X : R[X]) • A.map C

private def auxMat (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  (pencil A).adjugate.map (fun p => p.coeff k)

private theorem trace_id (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    A.charpolyRev.coeff (k+1) * ((k : R) + 1) = -(auxMat A k * A).trace := by
  have hd : (pencil A).map derivative = -(A.map C) := by
    ext i j
    by_cases h : i = j <;> simp [pencil, h, derivative_mul]
  rw [← coeff_derivative]
  change (derivative (pencil A).det).coeff k = _
  rw [jacobi, hd, Matrix.mul_neg, trace_neg, coeff_neg]
  simp only [trace, diag_apply, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply,
    coeff_mul_C, auxMat]

private theorem adj_id (A : Matrix (Fin n) (Fin n) R) :
    (pencil A).adjugate =
      (X : R[X]) • ((pencil A).adjugate * A.map C) + A.charpolyRev • 1 := by
  have h := adjugate_mul (pencil A)
  change (pencil A).adjugate * (1 - (X : R[X]) • A.map C) = A.charpolyRev • 1 at h
  rw [mul_sub, mul_one, Matrix.mul_smul] at h
  exact sub_eq_iff_eq_add'.mp h

private theorem aux_zero (A : Matrix (Fin n) (Fin n) R) : auxMat A 0 = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) R[X] => (M i j).coeff 0) (adj_id A)
  by_cases e : i = j <;> simpa [auxMat, Matrix.one_apply, e, coeff_zero_eq_eval_zero] using h

private theorem aux_succ (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    auxMat A (k+1) = auxMat A k * A + A.charpolyRev.coeff (k+1) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) R[X] => (M i j).coeff (k+1)) (adj_id A)
  by_cases e : i = j <;>
    simpa [auxMat, Matrix.one_apply, e, coeff_X_mul, Matrix.mul_apply, finsetSum_coeff,
      coeff_mul_C] using h

private theorem sweep_spec (n k : ℕ) :
    sweep n k = ((core n).charpolyRev.coeff k, auxMat (core n) k) := by
  induction k with
  | zero => simp [sweep, aux_zero, coeff_zero_eq_eval_zero]
  | succ k ih =>
    have hc : -(auxMat (core n) k * core n).trace * C ((k : ℚ) + 1)⁻¹ =
        (core n).charpolyRev.coeff (k+1) := by
      rw [← trace_id, mul_assoc]
      have h : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [show (k : ℚ[X]) + 1 = C ((k : ℚ) + 1) by simp, ← map_mul,
        mul_inv_cancel₀ h, map_one, mul_one]
    simp only [sweep, ih, hc, aux_succ]

private theorem column_spec (n j : ℕ) (hj : j ≤ n) :
    column n j = (core n).charpoly.coeff j := by
  unfold column
  rw [sweep_spec, ← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim,
    Fintype.card_fin, revAt_le (Nat.sub_le n j), Nat.sub_sub_self hj]

private def tailB (n : ℕ) (w : ℂ) := (B n w).submatrix Fin.succ Fin.succ

private theorem reduced_spec (n : ℕ) (w : ℂ) : reduced n w = (tailB n w).charpoly := by
  let f : ℚ[X] →+* ℂ := (aeval w).toRingHom
  have hm : tailB n w = (core n).map f := by
    ext i j
    simp [tailB, B, core, f, div_eq_mul_inv]
  rw [hm, charpoly_map]
  have hp : ((core n).charpoly.map f).natDegree < n+1 := by
    rw [← charpoly_map, charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_self _
  rw [as_sum_range_C_mul_X_pow' _ hp]
  refine sum_congr rfl fun j hj => ?_
  rw [column_spec n j (Nat.le_of_lt_succ (mem_range.mp hj)), coeff_map]
  rfl

private theorem factor (n : ℕ) (w : ℂ) :
    (B n w).charpoly = (X - 1) * reduced n w := by
  rw [reduced_spec]
  have hm : (B n w).charmatrix.submatrix Fin.succ Fin.succ = (tailB n w).charmatrix := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [tailB]
    · rw [submatrix_apply, charmatrix_apply_ne _ _ _ (Fin.succ_injective n |>.ne e),
        charmatrix_apply_ne _ _ _ e]
      rfl
  rw [charpoly, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · rw [Fin.succAbove_zero, hm]
    simp [B, charpoly]
  · intro i _
    simp [B]

/- 从总和为 -1 的分式中选取模最大的项。其余 n-1 项给出更新后圆盘的半径。 -/
private theorem disks (z d t : Fin n → ℂ) (x : ℂ)
    (hs : ∑ i, t i = -1) (ht : ∀ i, t i * (x - z i) = d i) :
    ∃ i, ‖x - (z i - d i)‖ ≤ ((n - 1 : ℕ) : ℝ) * ‖d i‖ := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    exact neg_ne_zero.mpr one_ne_zero hs.symm
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun j => ‖t j‖) hn
  refine ⟨i, ?_⟩
  let s := (univ : Finset (Fin n)).erase i
  have hsum : ∑ j ∈ s, t j = -1 - t i := by
    rw [← hs]
    exact eq_sub_of_add_eq (sum_erase_add _ _ hi)
  have he : x - (z i - d i) = -(∑ j ∈ s, t j) * (x - z i) := by
    rw [hsum, ← ht i]
    ring
  have hb : ‖∑ j ∈ s, t j‖ ≤ ((n - 1 : ℕ) : ℝ) * ‖t i‖ := by
    calc
      _ ≤ ∑ j ∈ s, ‖t j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ s, ‖t i‖ := sum_le_sum fun j _ => hmax j (mem_univ j)
      _ = _ := by simp [s, card_erase_of_mem hi]
  rw [he, norm_mul, norm_neg, ← ht i, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem enclosure (w : ℂ) (z : Fin n → ℂ) (hz : Function.Injective z)
    (x : ℂ) (hx : (reduced n w).eval x = 0) :
    ∃ i, ‖x - step w z i‖ ≤ ((n - 1 : ℕ) : ℝ) * ‖correction w z i‖ := by
  by_cases hnode : ∃ i, x = z i
  · obtain ⟨i, rfl⟩ := hnode
    exact ⟨i, by simp [step, correction, hx]⟩
  have hne : ∀ i ∈ univ, x ≠ z i := fun i _ hi => hnode ⟨i, hi⟩
  let p := reduced n w
  let q := Lagrange.nodal univ z
  have hp : p.Monic := by
    rw [show p = _ from reduced_spec n w]
    exact charpoly_monic _
  have hd : p.degree = ((univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [show p = _ from reduced_spec n w, charpoly_degree_eq_dim, card_univ]
  have hdeg : (p - q).degree < ((univ : Finset (Fin n)).card : WithBot ℕ) := by
    have hq : q.Monic := Lagrange.nodal_monic
    exact (degree_sub_lt_left (hd.trans Lagrange.degree_nodal.symm) hp.ne_zero
      (hp.leadingCoeff.trans hq.leadingCoeff.symm)).trans_eq hd
  have hint : p - q = Lagrange.interpolate univ z (fun i => p.eval (z i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hz.injOn hdeg
    intro i hi
    rw [eval_sub, show q.eval (z i) = 0 from Lagrange.eval_nodal_at_node hi, sub_zero]
  let t := fun i => Lagrange.nodalWeight univ z i * (x - z i)⁻¹ * p.eval (z i)
  have hsum : ∑ i, t i = -1 := by
    have e := congrArg (Polynomial.eval x) hint
    rw [eval_sub, show p.eval x = 0 from hx, zero_sub,
      Lagrange.eval_interpolate_not_at_node _ hne] at e
    apply mul_left_cancel₀ (Lagrange.eval_nodal_not_at_node hne)
    rw [mul_neg_one]
    exact e.symm
  apply disks z (correction w z) t x hsum
  intro i
  change (Lagrange.nodalWeight univ z i * (x - z i)⁻¹ * p.eval (z i)) * (x - z i) =
    p.eval (z i) / ∏ j ∈ univ.erase i, (z i - z j)
  rw [Lagrange.nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_right_comm _ (p.eval (z i)), mul_assoc _ (x - z i)⁻¹,
    inv_mul_cancel₀ (sub_ne_zero.mpr (hne i (mem_univ i))), mul_one, mul_comm]

end CarlemanProof

open CarlemanProof

theorem OMA.solution : type_of% @OMA.S_mo_145062_c2.main := by
  intro n w
  have hs : ∀ x : ℂ, x ∈ spectrum ℂ (B n w) ↔ x = 1 ∨ (reduced n w).eval x = 0 := by
    intro x
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, factor, Polynomial.IsRoot, eval_mul,
      eval_sub, eval_X, eval_one, mul_eq_zero, sub_eq_zero]
  refine ⟨factor n w, hs, ?_⟩
  intro z hz x hx
  exact ((hs x).mp hx).imp_right (enclosure w z hz x)

end
