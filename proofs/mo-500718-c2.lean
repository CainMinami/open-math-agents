import OMAStatements.S_mo_500718_c2
open Matrix OMA.S_mo_500718_c2

private theorem composed (m : ℕ) (f : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (composeEval m f).det = ∏ i, (f i).det := by
  induction m with
  | zero => simp [composeEval]
  | succ m ih => rw [composeEval, det_mul, ih, Fin.prod_univ_succ]

private theorem quad (a b c d : ℂ) :
    (!![a-c, -a*(d-b); b-d, c-a-b*(d-b)]).det =
    (!![a,b,1,0; c,d,1,0; 0,a,b,1; 0,c,d,1]).det := by
  rw [det_fin_two, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, submatrix, Fin.succAbove]
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_500718_c2.main := by
  intro n s t
  constructor
  · rw [(blockTriangular_blockDiagonal' (directions s t)).det_fintype]
    refine Finset.prod_congr rfl fun k _ => ?_
    let e : Fin k.val ≃ {x : (Σ l : Fin n, Fin l.val) // x.fst = k} :=
      ⟨fun i => ⟨⟨k,i⟩, rfl⟩, fun x => x.property ▸ x.val.snd,
       by intro i; rfl, by rintro ⟨⟨l,i⟩,h⟩; change l = k at h; subst l; rfl⟩
    rw [← det_reindex_self e.symm]
    have he : reindex e.symm e.symm
        ((blockDiagonal' (directions s t)).toSquareBlock Sigma.fst k) = directions s t k := by
      ext i j
      change blockDiagonal' (directions s t) ⟨k,i⟩ ⟨k,j⟩ = _
      simp
    rw [he, directions, det_projVandermonde]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp [det_fin_three]
    <;> ring
  · rw [det_blockDiagonal]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [quadBlock, composed]
    exact Finset.prod_congr rfl fun i _ => quad _ _ _ _
