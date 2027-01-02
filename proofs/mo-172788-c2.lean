import OMAStatements.S_mo_172788_c2

open OMA.S_mo_172788_c2 Matrix MeasureTheory

private lemma omega_eq {n : ℕ} (u v : E n) :
    omega u v = -(u ⬝ᵥ (J (Fin n) ℝ *ᵥ v)) := by
  simp [omega, J, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, Matrix.neg_apply,
    Finset.sum_sub_distrib]
  ring

private lemma omega_mulVec {n : ℕ} (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u v : E n) :
    omega (B *ᵥ u) (B *ᵥ v) = -(u ⬝ᵥ ((Bᵀ * J (Fin n) ℝ * B) *ᵥ v)) := by
  rw [omega_eq, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    mulVec_mulVec, mulVec_mulVec]

private lemma matrix_ext_of_dot {n : ℕ} (P Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h : ∀ u v : E n, u ⬝ᵥ (P *ᵥ v) = u ⬝ᵥ (Q *ᵥ v)) : P = Q := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single_one] using this

private lemma clm_apply_eq {n : ℕ} (L : E n →L[ℝ] ℝ) (w : E n) :
    L w = (fun k => L (e k)) ⬝ᵥ w := by
  have := LinearMap.pi_apply_eq_sum_univ (L : E n →ₗ[ℝ] ℝ) w
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
  rw [this, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  congr 2
  funext j
  simp [e, Pi.single_apply, eq_comm]

private lemma grad_comp {n : ℕ} (φ : E n → E n) (f : E n → ℝ) (z : E n)
    (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f (φ z)) :
    (fun k => fderiv ℝ (f ∘ φ) z (e k)) =
      (LinearMap.toMatrix' (fderiv ℝ φ z : E n →ₗ[ℝ] E n))ᵀ *ᵥ
        (fun k => fderiv ℝ f (φ z) (e k)) := by
  funext k
  rw [fderiv_comp z hf hφ, ContinuousLinearMap.comp_apply, clm_apply_eq, mulVec_transpose,
    vecMul, dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

private lemma pb_eq {n : ℕ} (f g : E n → ℝ) (z : E n) :
    poissonBracket f g z = omega (fun k => fderiv ℝ f z (e k)) (fun k => fderiv ℝ g z (e k)) :=
  rfl

private lemma sympl_iff_matrix {n : ℕ} (A : E n →L[ℝ] E n) :
    (∀ u v, omega (A u) (A v) = omega u v) ↔
      LinearMap.toMatrix' (A : E n →ₗ[ℝ] E n) ∈ symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.mem_iff']
  set M := LinearMap.toMatrix' (A : E n →ₗ[ℝ] E n)
  have hA : ∀ u, A u = M *ᵥ u := fun u => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  constructor
  · intro h
    apply matrix_ext_of_dot
    intro u v
    have := h u v
    rw [hA, hA, omega_mulVec, omega_eq] at this
    linarith
  · intro h u v
    rw [hA, hA, omega_mulVec, omega_eq, h]

/-- Forward direction (symplectic implies bracket preserving). NOT CLAIMED: credited to the public
Lean in makai891124-prog/das-self-evolving-orchestrator
(`poissonBracket_pullback_of_hasFDerivAt_symplectic`); kept only as a helper, not part of main. -/
private lemma forward_credited {n : ℕ} (φ : E n → E n) (hφ : Differentiable ℝ φ) :
    IsSymplectic φ → KoopmanPreservesBracket φ := by
  intro h f g hf hg z
  have hM := (sympl_iff_matrix (fderiv ℝ φ z)).mp (h z)
  have hM2 := SymplecticGroup.mem_iff.mp hM
  rw [pb_eq, pb_eq, grad_comp φ f z (hφ z) (hf _), grad_comp φ g z (hφ z) (hg _),
    omega_mulVec, transpose_transpose, hM2, omega_eq]

/-- Converse direction (claimed, item 1 of main): a bracket preserving Koopman operator comes from
a symplectic map. -/
private lemma converse {n : ℕ} (φ : E n → E n) (hφ : Differentiable ℝ φ) :
    KoopmanPreservesBracket φ → IsSymplectic φ := by
  intro h z
  rw [sympl_iff_matrix, SymplecticGroup.mem_iff]
  set M := LinearMap.toMatrix' (fderiv ℝ φ z : E n →ₗ[ℝ] E n)
  ext k l
  have hk := h (fun w => w k) (fun w => w l)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) k).differentiable
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) l).differentiable z
  have hgrad : ∀ (m : Fin n ⊕ Fin n) (y : E n),
      (fun j => fderiv ℝ (fun w : E n => w m) y (e j)) = Pi.single m 1 := by
    intro m y
    have : fderiv ℝ (fun w : E n => w m) y =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) m :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) m).fderiv
    rw [this]
    funext j
    simp [e, Pi.single_apply, eq_comm]
  have hcomp : ∀ m : Fin n ⊕ Fin n,
      (fun j => fderiv ℝ ((fun w : E n => w m) ∘ φ) z (e j)) = Mᵀ *ᵥ Pi.single m 1 := by
    intro m
    rw [grad_comp φ (fun w : E n => w m) z (hφ z) (by fun_prop), hgrad]
  rw [pb_eq, pb_eq, hcomp, hcomp, hgrad, hgrad, omega_mulVec, omega_eq,
    transpose_transpose] at hk
  simpa [mulVec_single_one] using hk

private lemma mp_of_matrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hdet : M.det = 1) : MeasurePreserving (⇑(Matrix.toLin' M)) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
  simp

/-- Linear Liouville (linear symplectic maps preserve Lebesgue measure). NOT CLAIMED: credited to
the public Lean in makai891124-prog/das-self-evolving-orchestrator
(`symplecticPhaseCLE_measurePreserving`); kept only as a helper, not part of main. -/
private lemma liouville_linear_credited {n : ℕ} (A : E n →L[ℝ] E n) (h : IsSymplectic (⇑A)) :
    MeasurePreserving (⇑A) volume volume := by
  have h0 := h 0
  rw [A.fderiv] at h0
  have hM := (sympl_iff_matrix A).mp h0
  have hdet := SymplecticGroup.det_eq_one hM
  have hfun : (⇑A : E n → E n) = ⇑(Matrix.toLin' (LinearMap.toMatrix' (A : E n →ₗ[ℝ] E n))) := by
    rw [Matrix.toLin'_toMatrix']; rfl
  rw [hfun]
  exact mp_of_matrix _ hdet

private lemma shear_eq :
    shear = ⇑(Matrix.toLin' (transvection (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inl 1) (1 : ℝ))) := by
  funext z k
  rw [Matrix.toLin'_apply, transvection, add_mulVec, one_mulVec]
  simp only [shear, Pi.add_apply, Function.update_apply]
  split_ifs with hk
  · subst hk
    simp [mulVec, dotProduct, single_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, single_apply]
    intro h
    exact absurd h.symm hk

theorem OMA.solution : type_of% @OMA.S_mo_172788_c2.main := by
  refine ⟨fun n φ hφ => converse φ hφ, ?_, ?_⟩
  · rw [shear_eq]
    exact mp_of_matrix _ (det_transvection_of_ne _ _ (by simp) _)
  · intro h
    have hd : Differentiable ℝ shear := by
      rw [shear_eq]
      exact (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (transvection (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inl 1) (1 : ℝ)))).differentiable
    have hs := converse shear hd h
    have hfd : ∀ z, fderiv ℝ shear z = LinearMap.toContinuousLinearMap
        (Matrix.toLin' (transvection (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inl 1) (1 : ℝ))) := by
      intro z
      rw [shear_eq]
      exact (LinearMap.toContinuousLinearMap _).fderiv
    have := hs 0 (e (Sum.inl 1)) (e (Sum.inr 0))
    rw [hfd] at this
    simp only [LinearMap.coe_toContinuousLinearMap'] at this
    rw [← shear_eq] at this
    simp [omega, shear, e, Fin.sum_univ_two, Function.update_apply, Pi.single_apply] at this
