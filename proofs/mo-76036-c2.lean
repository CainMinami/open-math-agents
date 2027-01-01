import OMAStatements.S_mo_76036_c2

open MvPolynomial OMA.S_mo_76036_c2

theorem OMA.solution : type_of% @OMA.S_mo_76036_c2.main := by
  intro n M
  have hs : (orbitPoly M).IsSymmetric := by
    intro e
    unfold orbitPoly
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft e)
    intro σ
    rw [rename_rename]
    rfl
  refine ⟨hs, ?_⟩
  intro l hl
  have hv (i : Fin n) : aeval l (esymm (Fin n) ℂ (i.val + 1)) = signedCoeffs M i := by
    rw [aeval_esymm_eq_multiset_esymm, signedCoeffs, hl]
    let s := Finset.univ.val.map l
    have hc : s.card = n := by simp [s]
    have ht := s.prod_X_sub_C_coeff (k := n - (i.val + 1)) (by omega)
    rw [hc, show n - (n - (i.val + 1)) = i.val + 1 by omega] at ht
    rw [show (∏ j, (Polynomial.X - Polynomial.C (l j))) =
        (s.map fun t => Polynomial.X - Polynomial.C t).prod by
          simp [s, Finset.prod, Function.comp_def], ht,
        ← mul_assoc, ← mul_pow]
    simp [s]
  let E := esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)
  let q := E.symm ⟨orbitPoly M, hs⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1)) q = orbitPoly M := by
    rw [← esymmAlgHom_apply]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨orbitPoly M, hs⟩)
  have ha : (aeval l).comp (aeval (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1))) =
      aeval (signedCoeffs M) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, hv]
  change _ = aeval (signedCoeffs M) q
  rw [← ha, AlgHom.comp_apply, he, orbitPoly, map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  rw [← AlgHom.comp_apply, AlgHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, AlgHom.mapMatrix_apply]
