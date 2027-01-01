import OMAStatements.S_mo_262061_c2

open Matrix Module.End

private theorem spectral {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (hs : Aᵀ = A) (hd : Function.Injective d)
    (h : ∀ i, ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = d i • v ∧ IsSquare (v ⬝ᵥ v)) :
    ∃ U : Matrix (Fin n) (Fin n) K,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ := by
  choose v hv he hsq using h
  have orth (i j : Fin n) (hne : i ≠ j) : v i ⬝ᵥ v j = 0 := by
    have e : d i * (v i ⬝ᵥ v j) = d j * (v i ⬝ᵥ v j) := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← he i, ← smul_eq_mul,
        ← dotProduct_smul, ← he j, dotProduct_mulVec, ← mulVec_transpose, hs]
    exact (mul_eq_zero.mp (show (d i - d j) * (v i ⬝ᵥ v j) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr (hd.ne hne))
  let V : Matrix (Fin n) (Fin n) K := of fun i j => v j i
  have unitV : IsUnit V := by
    apply linearIndependent_cols_iff_isUnit.mp
    change LinearIndependent K v
    apply eigenvectors_linearIndependent' A.mulVecLin d hd
    intro i
    exact ⟨mem_eigenspace_iff.mpr (he i), hv i⟩
  -- 特征向量构成基，故没有一列能与所有列正交。
  have norm_ne (i : Fin n) : v i ⬝ᵥ v i ≠ 0 := by
    intro hz
    apply hv i
    apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose V).mpr unitV)
    rw [mulVec_zero]
    funext j
    change v j ⬝ᵥ v i = 0
    by_cases hj : j = i
    · subst j
      exact hz
    · exact orth j i hj
  choose r hr using (show ∀ i, ∃ a : K, v i ⬝ᵥ v i = a * a from hsq)
  have rn (i : Fin n) : r i ≠ 0 := by
    intro hz
    exact norm_ne i (by rw [hr, hz, zero_mul])
  let u (i : Fin n) := (r i)⁻¹ • v i
  let U : Matrix (Fin n) (Fin n) K := of fun i j => u j i
  have left : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change u i ⬝ᵥ u j = _
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, hr, inv_mul_cancel_left₀ (rn i), inv_mul_cancel₀ (rn i)]
    · rw [if_neg hij, orth i j hij, mul_zero, mul_zero]
  have right : U * Uᵀ = 1 := mul_eq_one_comm.mp left
  have eig : A * U = U * diagonal d := by
    ext i j
    rw [mul_diagonal, mul_comm]
    change (A *ᵥ u j) i = (d j • u j) i
    rw [show A *ᵥ u j = d j • u j by
      unfold u
      rw [mulVec_smul, he, smul_comm]]
  exact ⟨U, left, right, by rw [← eig, Matrix.mul_assoc, right, Matrix.mul_one]⟩

theorem OMA.solution : type_of% @OMA.S_mo_262061_c2.main := by
  intro p hp n
  refine ⟨fun A d => spectral A d, ?_⟩
  intro A d hs hd h
  apply spectral A d hs hd
  intro i
  obtain ⟨v, hv, he⟩ := h i
  exact ⟨v, hv, he, IsAlgClosed.exists_eq_mul_self _⟩
