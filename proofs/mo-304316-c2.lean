import OMAStatements.S_mo_304316_c2
open Matrix OMA.S_mo_304316_c2

theorem OMA.solution : type_of% @OMA.S_mo_304316_c2.main := by
  intro R inst a _ n x
  have hz (s t : State a n) (h : t.1 ≤ s.1) : edges a x s t = 0 := by
    simp only [edges, of_apply]
    split
    · apply Finset.sum_eq_zero
      intro k _
      apply if_neg
      rintro ⟨_, rfl⟩
      exact (Nat.not_succ_le_self _) h
    · rfl
  have ht : (1 - edges a x).BlockTriangular Prod.fst := by
    intro s t h
    have ne : s ≠ t := by rintro rfl; exact lt_irrefl _ h
    rw [Matrix.sub_apply, hz s t h.le, sub_zero, Matrix.one_apply, if_neg ne]
  have hd : (1 - edges a x).det = 1 := by
    rw [ht.det_fintype]
    apply Finset.prod_eq_one
    intro k _
    have hb : (1 - edges a x).toSquareBlock Prod.fst k = 1 := by
      ext s t
      change (1 - edges a x) s.val t.val = _
      rw [Matrix.sub_apply, hz _ _ (le_of_eq (t.property.trans s.property.symm)), sub_zero,
        Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.val_inj]
    rw [hb, det_one]
  let v : State a n → R := fun s => monomial x (a.drop s.1.val) s.2.val
  have hv : (1 - edges a x) *ᵥ v = terminal a n := by
    rw [sub_mulVec, one_mulVec]
    funext s
    simp only [Pi.sub_apply, mulVec, dotProduct, edges, of_apply, terminal]
    by_cases h : s.1.val < a.length
    · simp only [dif_pos h, if_neg h.ne, sub_eq_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      unfold v
      rw [List.drop_eq_getElem_cons h, monomial]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : s.2.val ≤ k.val
      · simp [hk, ite_mul]
      · simp [hk]
    · have he : s.1.val = a.length := by omega
      simp [v, he, monomial]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, ← hv, mulVec_mulVec,
    adjugate_mul, hd, one_smul, one_mulVec]
  simp [v]
