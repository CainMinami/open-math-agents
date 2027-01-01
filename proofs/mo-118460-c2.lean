import OMAStatements.S_mo_118460_c2
open Matrix Equiv OMA.S_mo_118460_c2
variable {n : ℕ}
private theorem entry (σ : Perm (Fin n)) (i j : Fin n) :
    action n σ i j = if σ j = i then 1 else 0 := by
  simp [action, Perm.permMatrix, PEquiv.toMatrix, Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

private theorem col (A : Matrix (Fin n) (Fin n) ℤ)
    (h : orthogonalPoints n A) (j : Fin n) : ∃! i, A i j = 1 := by
  have e := congrArg (fun B : Matrix (Fin n) (Fin n) ℤ => B j j) h.2.1
  simp only [mul_apply, transpose_apply, one_apply_eq] at e
  have q (i : Fin n) : A i j * A i j = if A i j = 1 then 1 else 0 := by
    rcases h.1 i j with a|a <;> simp [a]
  simp_rw [q] at e
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at e
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter
    (fun i => A i j = 1)).card = 1 by exact_mod_cast e)
  have m (k : Fin n) : A k j = 1 ↔ k = i := by
    simpa using (show k ∈ Finset.univ.filter (fun i => A i j = 1) ↔ k ∈ ({i} : Finset _) by rw [hi])
  exact ⟨i, (m i).mpr rfl, fun k => (m k).mp⟩

private theorem ortho (σ : Perm (Fin n)) : orthogonalPoints n (action n σ) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [entry]; split <;> simp
  · change (σ⁻¹.permMatrix ℤ)ᵀ * σ⁻¹.permMatrix ℤ = 1
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  · change σ⁻¹.permMatrix ℤ * (σ⁻¹.permMatrix ℤ)ᵀ = 1
    rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

private theorem onto (A : Matrix (Fin n) (Fin n) ℤ) (h : orthogonalPoints n A) :
    ∃ σ, action n σ = A := by
  have ht : orthogonalPoints n Aᵀ := by
    unfold orthogonalPoints
    rw [transpose_transpose]
    exact ⟨fun i j => h.1 j i, h.2.2, h.2.1⟩
  choose f hf using fun j => (col A h j).exists
  have inj : Function.Injective f := by
    intro i j e
    exact (col Aᵀ ht (f j)).unique (show A (f j) i = 1 from e ▸ hf i) (hf j)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext i j
  rw [entry]
  change (if f j = i then (1 : ℤ) else 0) = A i j
  split
  · subst i; exact (hf j).symm
  · rename_i ne
    exact (h.1 i j).elim Eq.symm fun a => (ne ((col A h j).unique (hf j) a)).elim

private theorem oriented (σ : Perm (Fin n)) :
    (action n σ).det = 1 ↔ σ ∈ alternatingGroup (Fin n) := by
  change (σ⁻¹.permMatrix ℤ).det = 1 ↔ Perm.sign σ = 1
  rw [det_permutation, Perm.sign_inv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_118460_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ e
    apply Equiv.ext
    intro j
    have a := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A (τ j) j) e
    simpa [entry] using a
  · ext A
    exact ⟨by rintro ⟨σ, rfl⟩; exact ortho σ, onto A⟩
  · ext A
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨ortho σ.val, (oriented σ.val).mpr σ.property⟩
    · intro h
      change specialPoints n A at h
      obtain ⟨σ, rfl⟩ := onto A h.1
      exact ⟨⟨σ, (oriented σ).mp h.2⟩, rfl⟩
