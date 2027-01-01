import OMAStatements.S_mo_273645_c2

open OMA.S_mo_273645_c2

private theorem frame {F A : Type} [Field F] [Ring A] [Algebra F A]
    {p : ℕ} [NeZero p] (e : Module.Basis (I p) F A) :
    Nonempty (A ≃ₐ[F] M p F) ↔
      ∃ (v w : N p → A) (C : I p → M p F),
        (∀ s i, e s * v i = ∑ j, C s j i • v j) ∧ ∑ i, v i * w i = 1 := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun i => f.symm (Matrix.single i 0 1),
      fun i => f.symm (Matrix.single 0 i 1), fun s => f (e s), ?_, ?_⟩
    · intro s i
      apply f.injective
      simp only [map_mul, map_sum, map_smul, AlgEquiv.apply_symm_apply]
      ext k l
      by_cases h : l = 0
      · subst l
        simp [Matrix.mul_single_apply_same, Matrix.sum_apply, Matrix.single_apply]
      · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, Matrix.sum_apply,
          Ne.symm h]
    · apply f.injective
      simp only [map_sum, map_mul, AlgEquiv.apply_symm_apply,
        Matrix.single_mul_single_same, one_mul, Matrix.sum_single_one, map_one]
  rintro ⟨v, w, C, hv, hw⟩
  let T : A →ₗ[F] M p F := e.constr F C
  have act (x : A) (i : N p) : x * v i = ∑ j, T x j i • v j := by
    obtain ⟨u, rfl⟩ := e.equivFun.symm.surjective x
    rw [e.equivFun_symm_apply]
    simp only [Finset.sum_mul, smul_mul_assoc, hv, Finset.smul_sum, map_sum,
      map_smul, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul, smul_smul,
      smul_eq_mul, T, Module.Basis.constr_basis]
    rw [Finset.sum_comm]
  let D : M p F →ₗ[F] A :=
    { toFun := fun U => ∑ i, (∑ j, U j i • v j) * w i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib, add_mul]
      map_smul' := by intros; simp [Finset.smul_sum, ← smul_mul_assoc, smul_smul] }
  have decode (x : A) : D (T x) = x := by
    change ∑ i, (∑ j, T x j i • v j) * w i = x
    simp_rw [← act, mul_assoc]
    rw [← Finset.mul_sum, hw, mul_one]
  have dt : Function.Injective T := Function.LeftInverse.injective decode
  let := Module.Finite.of_basis e
  have dim : Module.finrank F A = Module.finrank F (M p F) := by
    simp [M, Module.finrank_eq_card_basis e, Module.finrank_matrix, I]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp dt
  have inj : Function.Injective D := by
    intro U V h
    obtain ⟨x, rfl⟩ := sur U
    obtain ⟨y, rfl⟩ := sur V
    rw [decode, decode] at h
    rw [h]
  refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective T ⟨dt, sur⟩) ?_ ?_⟩
  · change T 1 = 1
    apply inj
    rw [decode]
    simp [D, Matrix.one_apply, ite_smul, hw]
  · intro x y
    change T (x * y) = T x * T y
    apply inj
    rw [decode]
    have col (i : N p) : ∑ j, (T x * T y) j i • v j = (x * y) * v i := by
      rw [mul_assoc, act y]
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.mul_sum, mul_smul_comm,
        act x, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    change x * y = ∑ i, (∑ j, (T x * T y) j i • v j) * w i
    simp_rw [col, mul_assoc (x * y)]
    rw [← Finset.mul_sum, hw, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_273645_c2.main := by
  intro F _ p _ _ z _ a b c d A _ _ e he
  let L := e.equivFun.symm
  have unit : e 0 = 1 := by
    have left (t : I p) : e 0 * e t = e t := by
      rw [he]
      simp [coeff, addIdx, Nat.div_eq_of_lt (Fin.isLt t.1.1), Nat.div_eq_of_lt (Fin.isLt t.1.2), Nat.div_eq_of_lt (Fin.isLt t.2.1), Nat.div_eq_of_lt (Fin.isLt t.2.2)]
    have H : LinearMap.mulLeft F (e 0) = (LinearMap.id : A →ₗ[F] A) :=
      e.ext fun t => left t
    simpa using DFunLike.congr_fun H (1 : A)
  have single (s : I p) : L (Pi.single s 1) = e s := by
    simp [L, Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul]
  have step (s : I p) (v : I p → F) :
      L (shift z a b c d s v) = e s * L v := by
    unfold shift
    rw [show L v = ∑ t, v t • e t from e.equivFun_symm_apply v]
    simp only [map_sum, map_smul, single, Finset.mul_sum, mul_smul_comm, he, smul_smul]
  have full (V W : N p → I p → F) :
      L (∑ i, ∑ s, V i s • shift z a b c d s (W i)) = ∑ i, L (V i) * L (W i) := by
    simp only [map_sum, map_smul, step]
    apply Finset.sum_congr rfl
    intro i _
    rw [show L (V i) = ∑ s, V i s • e s from e.equivFun_symm_apply (V i)]
    simp only [Finset.sum_mul, smul_mul_assoc]
  rw [frame e]
  constructor
  · rintro ⟨v, w, C, hv, hw⟩
    refine ⟨fun i => L.symm (v i), fun i => L.symm (w i), fun s j i => C s j i, ?_, ?_⟩
    · intro s i
      apply L.injective
      simp only [step, map_sum, map_smul, LinearEquiv.apply_symm_apply, hv]
    · apply L.injective
      rw [full, single, unit]
      simp only [LinearEquiv.apply_symm_apply, hw]
  · rintro ⟨V, W, C, hv, hw⟩
    refine ⟨fun i => L (V i), fun i => L (W i), fun s => Matrix.of (C s), ?_, ?_⟩
    · intro s i
      rw [← step, hv, map_sum]
      simp only [map_smul, Matrix.of_apply]
    · rw [← full, hw, single, unit]
