import OMAStatements.S_mo_129287_c2

open MvPolynomial Equiv.Perm

theorem OMA.solution : type_of% @OMA.S_mo_129287_c2.main := by
  intro R _ n p u hp h q
  let f := fun i : Fin (n + 1) =>
    Polynomial.aeval (X i : MvPolynomial (Fin (n + 1)) R) u * rename i.succAbove p
  have term (σ : Equiv.Perm (Fin (n + 1))) : rename σ h = f (σ 0) := by
    obtain ⟨⟨i,e⟩, rfl⟩ := decomposeFin.symm.surjective σ
    let s := decomposeFin.symm (i,e)
    have hu : (rename s).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin (n+1)) R)) =
        Polynomial.aeval (X i) := by
      ext
      simp [s, decomposeFin_symm_apply_zero]
    have he : ∃ a : Equiv.Perm (Fin n), s ∘ Fin.succ = i.succAbove ∘ a := by
      cases i using Fin.cases with
      | zero =>
        refine ⟨e, ?_⟩
        funext j
        simp [s, decomposeFin_symm_apply_succ]
      | succ k =>
        refine ⟨e.trans k.cycleRange, ?_⟩
        funext j
        simp [s, decomposeFin_symm_apply_succ, Fin.succAbove_cycleRange]
    obtain ⟨a,ha⟩ := he
    change rename s (_ * _) = f (s 0)
    have hs : s 0 = i := decomposeFin_symm_apply_zero i e
    rw [map_mul, ← AlgHom.comp_apply, hu, rename_rename, ha, ← rename_rename, hp a, hs]
  constructor
  · intro τ ht
    simp only [term, ht]
    rfl
  · rw [← Equiv.sum_comp decomposeFin.symm (fun σ => rename σ h), Fintype.sum_prod_type]
    simp only [term, decomposeFin_symm_apply_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    exact (Finset.smul_sum ..).symm
