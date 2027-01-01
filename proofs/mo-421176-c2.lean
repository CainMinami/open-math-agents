import OMAStatements.S_mo_421176_c2
open MvPolynomial OMA.S_mo_421176_c2

theorem OMA.solution : type_of% @OMA.S_mo_421176_c2.main := by
  intro k n _ P
  constructor
  · intro f
    let g : Tuple k n → MvPolynomial (Fin n) ℂ := fun i => rename i f
    let I := graphIdeal f n
    let q := Ideal.Quotient.mk I
    constructor
    · intro h
      have hz : aeval (R := ℂ) g P = 0 := by
        apply MvPolynomial.funext
        intro x
        rw [map_zero]
        have he : (eval x).comp (aeval (R := ℂ) g).toRingHom = eval (Lambda f x) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp
          · intro i
            simp [g, eval_rename, Lambda]
        exact (DFunLike.congr_fun he P).trans (h x)
      have hq : q.comp (rename (R := ℂ) (Sum.inr : Tuple k n → Fin n ⊕ Tuple k n)).toRingHom =
          (q.comp (rename Sum.inl).toRingHom).comp (aeval (R := ℂ) g).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [MvPolynomial.algebraMap_eq]
        · intro i
          change q (rename Sum.inr (X i)) = q (rename Sum.inl (aeval g (X i : MvPolynomial (Tuple k n) ℂ)))
          rw [rename_X, aeval_X]
          unfold g
          rw [rename_rename]
          rw [← sub_eq_zero, ← map_sub]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          exact Ideal.subset_span ⟨i, rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      refine (DFunLike.congr_fun hq P).trans ?_
      change q (rename Sum.inl (aeval g P)) = 0
      rw [hz, map_zero, map_zero]
    · intro h x
      let y : Fin n ⊕ Tuple k n → ℂ := Sum.elim x (Lambda f x)
      have hi : I ≤ RingHom.ker (eval y) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply RingHom.mem_ker.mpr
        rw [map_sub, eval_X, eval_rename]
        exact sub_self _
      have ht := RingHom.mem_ker.mp (hi h)
      rw [eval_rename] at ht
      exact ht
  · constructor
    · rintro ⟨f, h⟩
      exact ⟨eval (fun _ => 0) f, h (fun _ => 0)⟩
    · rintro ⟨c, h⟩
      refine ⟨C c, fun x => ?_⟩
      have hc : Lambda (C c : MvPolynomial (Fin k) ℂ) x = fun _ => c := by
        funext i
        exact eval_C c
      rw [hc]
      exact h

