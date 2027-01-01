import OMAStatements.S_mo_211274_c2

open scoped ComplexOrder
open Matrix OMA.S_mo_211274_c2

theorem OMA.solution : type_of% @OMA.S_mo_211274_c2.main := by
  refine ⟨2, 2, fun A => A.transpose.hadamard A.transpose,
    fun _ h => h.transpose.hadamard h.transpose,
    fun _ h => h.transpose.hadamard h.transpose, ?_, ?_, ?_, ?_⟩
  · intro cp
    -- The rank-one input has matrix units as blocks. Its image is the flip.
    let v : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have h := cp 2 _ (posSemidef_vecMulVec_self_star v)
    let e : Fin 2 → Fin 2 × Fin 2 := ![(0, 1), (1, 0)]
    have bad := (h.submatrix e).dotProduct_mulVec_nonneg ![1, -1]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply, e, amplify,
      hadamard_apply, Matrix.transpose, vecMulVec, v] at bad
  · ext i j
    simp [hadamard_apply]
  · refine ⟨1, 1, PosSemidef.one, PosSemidef.one, fun h => ?_⟩
    have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp only [hadamard_apply, transpose_apply, Matrix.add_apply, one_apply, if_true] at bad
    norm_num at bad
  · refine ⟨vecMulVec ![1, 1] (star ![1, 1]), posSemidef_vecMulVec_self_star _, ?_⟩
    intro c h
    have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [hadamard_apply, vecMulVec, one_apply] at bad
