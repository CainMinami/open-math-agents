import OMAStatements.S_mo_57276

open OMA.S_mo_57276 in
theorem OMA.solution : type_of% @OMA.S_mo_57276.main := by
  -- `rep p * emb τ` is exactly Mathlib's coset decomposition `decomposeFin.symm (p, τ)`
  have hdec : ∀ (n : ℕ) (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      rep p * emb τ = Equiv.Perm.decomposeFin.symm (p, τ) := by
    intro n p τ
    ext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [rep, emb]
    · simp [rep, emb]
  -- `emb` is a group homomorphism
  have hmul : ∀ (n : ℕ) (a b : Equiv.Perm (Fin n)), emb (a * b) = emb a * emb b := by
    intro n a b
    ext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [emb]
    · simp [emb]
  have hone : ∀ n : ℕ, emb (1 : Equiv.Perm (Fin n)) = 1 := by
    intro n
    ext x
    simp [emb]
  have hinv : ∀ (n : ℕ) (a : Equiv.Perm (Fin n)), emb a⁻¹ = (emb a)⁻¹ := by
    intro n a
    rw [eq_inv_iff_mul_eq_one, ← hmul, inv_mul_cancel, hone]
  -- the convolution identity on cosets
  have hconv : ∀ (n : ℕ) (g h : Equiv.Perm (Fin (n + 1)) → ℂ) (k : Fin (n + 1))
      (τ : Equiv.Perm (Fin n)),
      slice (conv g h) k τ = ∑ j : Fin (n + 1), conv (biSlice g k j) (slice h j) τ := by
    intro n g h k τ
    simp only [slice, conv, biSlice]
    have e1 : ∑ ρ : Equiv.Perm (Fin (n + 1)), g ρ * h (ρ⁻¹ * (rep k * emb τ))
        = ∑ σ : Equiv.Perm (Fin (n + 1)), g (rep k * emb τ * σ⁻¹) * h σ := by
      refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight (rep k * emb τ))) _ _
        (fun ρ => ?_)
      simp [mul_assoc]
    rw [e1, ← (Equiv.Perm.decomposeFin.symm).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft τ)) _ _ (fun β => ?_)
    simp [← hdec,hmul,hinv,mul_assoc]
  -- the Fourier transform turns convolution into a product
  have hF : ∀ (n d : ℕ) (r : Equiv.Perm (Fin n) →* Matrix (Fin d) (Fin d) ℂ)
      (a b : Equiv.Perm (Fin n) → ℂ), fourier r (conv a b) = fourier r a * fourier r b := by
    intro n d r a b
    simp only [OMA.S_mo_57276.fourier, conv, Finset.sum_smul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    refine Fintype.sum_equiv (Equiv.mulLeft ρ⁻¹) _ _ (fun π => ?_)
    simp [smul_mul_smul_comm,← map_mul]
    rw [smul_smul, mul_comm]
  refine ⟨?_, hconv, ?_⟩
  · intro n π
    refine ⟨Equiv.Perm.decomposeFin π, ?_, ?_⟩
    · simp [hdec]
    · intro q hq
      simpa using congrArg Equiv.Perm.decomposeFin ((hdec n q.1 q.2).symm.trans hq)
  · intro n d r g h k
    simp_rw [← hF,funext (hconv n g h k)]
    simp only [OMA.S_mo_57276.fourier,Finset.sum_smul]
    exact Finset.sum_comm
