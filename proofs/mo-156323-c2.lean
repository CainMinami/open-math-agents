import OMAStatements.S_mo_156323_c2

open Matrix Polynomial OMA.S_mo_156323_c2

private theorem stepPoly {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) Unit ℂ) (V : Matrix Unit (Fin n) ℂ) :
    (split D U V).charpoly + (pivot D U V).charpoly = X * D.charpoly := by
  let M := charmatrix (split D U V)
  let N := fromBlocks 1 (-(V.map C)) (-(U.map C)) (charmatrix D)
  let T := fromBlocks (Matrix.of fun (_ _ : Unit) => (X : ℂ[X]))
    (0 : Matrix Unit (Fin n) ℂ[X]) (-(U.map C)) (charmatrix D)
  let i : Unit ⊕ Fin n := .inl ()
  have hN : N.det = (pivot D U V).charpoly := by
    dsimp [N]
    rw [det_fromBlocks_one₁₁, Matrix.charpoly]
    congr 1
    ext j k
    simp [charmatrix_apply, pivot, Matrix.mul_apply]
    ring
  have hT : T.det = X * D.charpoly := by
    dsimp [T]
    rw [det_fromBlocks_zero₁₂, det_unique]
    rfl
  have h₁ : M.updateRow i (N i) = N := by
    ext j k
    cases j with
    | inl j => cases j; simp [i]
    | inr j =>
      cases k <;> simp [i, M, N, charmatrix_apply, split, diagonal_apply]
  have h₂ : M.updateRow i (M i + N i) = T := by
    ext j k
    cases j with
    | inl j =>
      cases j
      cases k <;> simp [i, M, N, T, split]
    | inr j =>
      cases k <;> simp [i, M, T, charmatrix_apply, split, diagonal_apply]
  have h := det_updateRow_add M i (M i) (N i)
  rw [h₂, h₁, hN, hT, updateRow_eq_self] at h
  exact h.symm

theorem OMA.solution : type_of% @OMA.S_mo_156323_c2.main := by
  refine ⟨fun _ => stepPoly, ?_⟩
  let p : Net := ⟨3,1,4,3,1,1⟩
  let q : Net := ⟨2,2,5,1,1,1⟩
  let r : Net := ⟨1,2,2,1,3,2⟩
  have formula (w : Net) :
      (K w).charpoly = X * (direct w).charpoly - (LGV w).charpoly :=
    eq_sub_of_add_eq (stepPoly _ _ _)
  refine ⟨p,q,r,?_,?_,?_,?_⟩
  · rw [formula, formula]
    norm_num [LGV, pivot, charpoly, det_fin_two, charmatrix_apply, diagonal_apply,
      direct, incoming, outgoing, Matrix.mul_apply, p, q]
    simp only [map_ofNat]
    ring
  · intro h
    have e := congrArg (Polynomial.eval 1) h
    norm_num [LGV, pivot, charpoly, det_fin_two, charmatrix_apply, diagonal_apply,
      direct, incoming, outgoing, Matrix.mul_apply, p, q] at e
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LGV, pivot, direct, incoming, outgoing, Matrix.mul_apply, p, r]
  · rw [formula, formula]
    intro h
    have e := congrArg (Polynomial.eval 2) h
    norm_num [LGV, pivot, charpoly, det_fin_two, charmatrix_apply, diagonal_apply,
      direct, incoming, outgoing, Matrix.mul_apply, p, r] at e
