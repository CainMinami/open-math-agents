import OMAStatements.S_mo_323166_c2

/- The lift equivalence and total differential construction adapt
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-323166.lean -/
open scoped DualNumber DirectSum
open OMA.S_mo_323166_c2

theorem OMA.solution : type_of% @OMA.S_mo_323166_c2.main := by
  intro K A _ _ _ p
  have corr : ∃ E : LiftAt p ≃ DerivationAt p, ∀ f a, (E f).val a = (f.val a).snd := by
    have D1 : ∀ D : DerivationAt p, D.1 1 = 0 := by
      intro D
      have h := D.2 1 1
      simp only [mul_one, map_one, one_mul] at h
      linear_combination -h
    let L : DerivationAt p → (A →ₗ[K] DualNumber K) := fun D =>
      { toFun := fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (D.1 a)
        map_add' := fun a b => by ext <;> simp
        map_smul' := fun c a => by ext <;> simp }
    have Lfst : ∀ D a, (L D a).fst = p a := by intro D a; simp [L]
    have Lsnd : ∀ D a, (L D a).snd = D.1 a := by intro D a; simp [L]
    refine ⟨{
      toFun := fun f => ⟨{ toFun := fun a => (f.1 a).snd, map_add' := by simp, map_smul' := by simp },
        fun a b => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, f.2, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]⟩
      invFun := fun D => ⟨AlgHom.ofLinearMap (L D)
        (by ext <;> simp [Lfst, Lsnd, D1 D])
        (fun a b => by
          ext
          · simp [Lfst]
          · simp only [Lsnd, Lfst, TrivSqZeroExt.snd_mul, D.2 a b, smul_eq_mul,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]), fun a => Lfst D a⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext a
        · rw [f.2]; exact Lfst _ a
        · exact Lsnd _ a
      right_inv := fun D => by
        apply Subtype.ext
        ext a
        simp [Lsnd] }, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := corr
  refine ⟨E, hE, ?_⟩
  intro M _ _ d hd
  let e : Module.End K (DirectSum ℤ M) :=
    DirectSum.toModule K ℤ _ (fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i))
  have he : ∀ i (x : M i), e (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) := by
    intro i x; simp [e]
  have hee : e * e = 0 := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, Module.End.mul_apply, he, hd, map_zero, LinearMap.zero_apply]
  let ρ := DualNumber.lift ⟨(Algebra.ofId K _, e), hee, fun a => Algebra.commutes' _ _ |>.symm⟩
  have hρ : ρ DualNumber.eps = e := by simp only [ρ, DualNumber.lift_apply_eps]
  have act (f : LiftAt p) (a : A) (i : ℤ) (x : M i) :
      (ρ.comp f.val) a (DirectSum.lof K ℤ M i x) =
        p a • DirectSum.lof K ℤ M i x +
        (E f).val a • DirectSum.lof K ℤ M (i - 1) (d i x) := by
    have split : f.val a = p a • (1 : DualNumber K) + (E f).val a • DualNumber.eps := by
      ext <;> simp [f.property, hE]
    rw [AlgHom.comp_apply, split, map_add, map_smul, map_smul, map_one, hρ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, he]
  refine ⟨ρ, ⟨by rw [hρ]; exact he, act, ?_⟩, ?_⟩
  · intro f g
    constructor
    · intro h
      by_cases hz : ∀ i (x : M i), d i x = 0
      · exact Or.inr hz
      push Not at hz
      obtain ⟨i, x, hx⟩ := hz
      left
      apply E.injective
      apply Subtype.ext
      apply LinearMap.ext
      intro a
      have eq := act f a i x
      rw [h, act] at eq
      have eq' := add_left_cancel eq
      have hn : DirectSum.lof K ℤ M (i - 1) (d i x) ≠ 0 := by
        intro h0
        apply hx
        simpa using congrArg (DirectSum.component K ℤ M (i - 1)) h0
      exact (smul_left_injective K hn) eq'.symm
    · rintro (rfl | hz)
      · rfl
      apply AlgHom.ext
      intro a
      apply DirectSum.linearMap_ext
      intro i
      ext x
      simp only [LinearMap.comp_apply, act, hz, map_zero, smul_zero]
  · intro σ h
    apply DualNumber.algHom_ext
    rw [hρ]
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, h.1 i x, he]
