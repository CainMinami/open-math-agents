import OMAStatements.S_mo_321210_c2

open Polynomial Matrix OMA.S_mo_321210_c2

private theorem realize {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    (p : R[X]) (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ M : Matrix (Fin n) (Fin n) R, M.charpoly = p := by
  subst n
  let b := AdjoinRoot.powerBasis' hm
  refine ⟨Algebra.leftMulMatrix b.basis b.gen, ?_⟩
  refine (charpoly_leftMulMatrix b).trans ?_
  symm
  apply minpoly.unique' R b.gen hm
  · change aeval (AdjoinRoot.root p) p = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  intro q hq
  apply or_iff_not_imp_left.mpr
  intro h0
  contrapose! hq
  rw [degree_eq_natDegree hm.ne_zero]
  exact b.dim_le_degree_of_root h0 hq

theorem OMA.solution : type_of% @OMA.S_mo_321210_c2.main := by
  intro R inst n hn
  cases subsingleton_or_nontrivial R with
  | inl h =>
    refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩ <;> intros <;> subsingleton
  | inr h =>
    let M := Matrix (Fin n) (Fin n) R
    let P := fun A B : M => A.charpoly + B.charpoly - X^n
    have existsRep (p : R[X]) : ∃ D : M, p.Monic → p.natDegree = n → D.charpoly = p := by
      by_cases hp : p.Monic ∧ p.natDegree = n
      · obtain ⟨D, hD⟩ := realize p hp.1 hp.2
        exact ⟨D, fun _ _ => hD⟩
      exact ⟨0, fun a b => (hp ⟨a,b⟩).elim⟩
    choose rep spec using existsRep
    let op := fun A B : M => rep (P A B)
    have law (A B : M) : (op A B).charpoly = P A B := by
      have top (D : M) : D.charpoly.coeff n = 1 := by
        simpa using D.charpoly_monic.coeff_natDegree
      have hc : (P A B).coeff n = 1 := by simp [P, top]
      have hl : (P A B).natDegree ≤ n := by
        apply (natDegree_sub_le _ _).trans
        exact max_le ((natDegree_add_le _ _).trans (by simp)) (by simp)
      exact spec _ (monic_of_natDegree_le_of_coeff_eq_one n hl hc)
        (natDegree_eq_of_le_of_coeff_ne_zero hl (hc ▸ one_ne_zero))
    refine ⟨op, ?_, ?_, law, ?_⟩
    · intro A B
      exact congrArg rep (show P A B = P B A by simp [P, add_comm])
    · intro A B C
      apply congrArg rep
      change (op A B).charpoly + C.charpoly - X^n = A.charpoly + (op B C).charpoly - X^n
      rw [law, law]
      unfold P
      abel
    · intro A B k hk hkn
      have ht : n - k < n := by omega
      simp [sigma, law, P, coeff_X_pow, ht.ne, mul_add]
