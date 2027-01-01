import OMAStatements.S_mo_163111_c2

open Matrix OMA.S_mo_163111_c2

variable {n d : ℕ} {ι : Type}

private theorem trailing_pd (F : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : F.PosDef) : (trailing F).PosDef := by
  let T : Matrix (Fin (n+1)) (Fin n) ℝ :=
    of fun i j => Fin.cases (motive := fun _ => ℝ) (-(F 0 j.succ / F 0 0)) (fun k => if k = j then 1 else 0) i
  have hp : F 0 0 ≠ 0 := h.diag_pos.ne'
  have ht : Function.Injective T.mulVec := by
    intro x y hxy
    funext i
    simpa [T, mulVec, dotProduct] using congrFun hxy i.succ
  have hm (i : Fin (n+1)) (j : Fin n) : (F * T) i j = trim F F i j := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ, T, trim]
    ring
  have hz (j : Fin n) : (F * T) 0 j = 0 := by
    rw [hm]
    simp [trim, div_self hp]
  have he : Tᴴ * (F * T) = trailing F := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hz]
    simp [T, hm, trailing]
  rw [← he, ← Matrix.mul_assoc]
  exact h.conjTranspose_mul_mul_same ht

private theorem split_product (F : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hp : F 0 0 ≠ 0) (L : Matrix ι (Fin (n+1)) ℝ)
    (X : Matrix (Fin (n+1)) (Fin d) ℝ) (i : ι) (j : Fin d) :
    (trim F L * X.submatrix Fin.succ id) i j =
      (L * X) i j - L i 0 / F 0 0 * (F * X) 0 j := by
  simp only [Matrix.mul_apply, trim, of_apply, submatrix_apply, id_eq,
    Fin.sum_univ_succ, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  field_simp
  ring

private theorem sweep_mul (k : ℕ) (F : Matrix (Fin k) (Fin k) ℝ) (h : F.PosDef)
    (L : Matrix ι (Fin k) ℝ) (X : Matrix (Fin k) (Fin d) ℝ) :
    sweep k F L (F * X) = L * X := by
  induction k with
  | zero => ext; simp [sweep, Matrix.mul_apply]
  | succ k ih =>
    have hp : F 0 0 ≠ 0 := h.diag_pos.ne'
    have hr : reduceRhs F (F * X) = trailing F * X.submatrix Fin.succ id := by
      ext i j
      exact (split_product F hp F X i.succ j).symm
    rw [sweep, hr, ih _ (trailing_pd F h)]
    ext i j
    rw [Matrix.add_apply, of_apply, split_product F hp]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_163111_c2.main := by
  intro a d f A B C D E F h
  dsimp only
  intro S hs
  have hf : F.PosDef := h.submatrix (e := Sum.inr) Sum.inr_injective
  have hw := sweep_mul f F hf (fromRows C E) (F⁻¹ * Eᵀ)
  rw [F.mul_nonsing_inv_cancel_left _ (F.isUnit_iff_isUnit_det.mp hf.isUnit),
    ← Matrix.mul_assoc] at hw
  unfold recover
  rw [hw]
  have hu : (fromRows C E * F⁻¹ * Eᵀ).submatrix Sum.inl id = C * F⁻¹ * Eᵀ := rfl
  have hv : (fromRows C E * F⁻¹ * Eᵀ).submatrix Sum.inr id = E * F⁻¹ * Eᵀ := rfl
  dsimp only
  rw [hu, hv, hs, sub_add_cancel]
