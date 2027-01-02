import OMAStatements.S_mo_53952_c2

open MvPolynomial Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_53952_c2.main := by
  intro K σ _ _ _ hK
  have hi := aleph0_le_mk σ
  constructor
  · intro I
    constructor
    · intro hI
      let fieldInst := Ideal.Quotient.field I
      let q := Ideal.Quotient.mk I
      have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
      have he : eval₂Hom (q.comp C) (fun i => q (X i)) = q := by
        apply MvPolynomial.ringHom_ext
        · intro r
          rw [eval₂Hom_C, RingHom.comp_apply]
        · intro i
          rw [eval₂Hom_X']
      refine ⟨_, inferInstanceAs (Field (MvPolynomial σ K ⧸ I)), q.comp C,
        fun i => q (X i), ?_, he.symm ▸ hq, ?_⟩
      · apply (mk_le_of_surjective hq).trans
        rw [MvPolynomial.cardinalMk_eq_max]
        exact sup_le (sup_le hK le_rfl) hi
      · rw [he]
        exact Ideal.mk_ker.symm
    · rintro ⟨L, inst, f, x, _, hs, rfl⟩
      exact RingHom.ker_isMaximal_of_surjective _ hs
  suffices h : ∀ (L : Type) [Field L] (f : K →+* L), #L ≤ #σ →
      ¬ Function.Surjective f →
      ∃ x : σ → L, Function.Surjective (eval₂Hom f x) ∧
        (RingHom.ker (eval₂Hom f x)).IsMaximal ∧
        ∀ a : σ → K, RingHom.ker (eval₂Hom f x) ≠ RingHom.ker (eval a) by
    refine ⟨h, ?_⟩
    have hp : #(Polynomial K) ≤ #σ := Polynomial.cardinalMk_le_max.trans (max_le hK hi)
    have hr : #(RatFunc K) ≤ #σ := by
      let g := algebraMap (Polynomial K) (RatFunc K)
      have hs : Function.Surjective (fun p : Polynomial K × Polynomial K => g p.1 / g p.2) :=
        fun y => ⟨(y.num, y.denom), RatFunc.num_div_denom y⟩
      apply (mk_le_of_surjective hs).trans
      rw [mk_prod, lift_id]
      exact (mul_le_mul' hp hp).trans (Cardinal.mul_eq_self hi).le
    have hn : ¬ Function.Surjective (algebraMap K (RatFunc K)) := by
      intro hs
      obtain ⟨c, hc⟩ := hs RatFunc.X
      apply RatFunc.transcendental_X (K := K)
      rw [← hc]
      exact isAlgebraic_algebraMap c
    obtain ⟨x, _, hm, ha⟩ := h _ _ hr hn
    exact ⟨_, hm, ha⟩
  intro L _ f hL hn
  obtain ⟨e⟩ := (show Nonempty (L ↪ σ) from hL)
  let x := Function.invFun e
  have hx : Function.Surjective x := Function.invFun_surjective e.injective
  have hs : Function.Surjective (eval₂Hom f x) := by
    intro y
    obtain ⟨i, rfl⟩ := hx y
    exact ⟨X i, eval₂Hom_X' f x i⟩
  refine ⟨x, hs, RingHom.ker_isMaximal_of_surjective _ hs, ?_⟩
  intro a ha
  apply hn
  intro y
  obtain ⟨i, rfl⟩ := hx y
  refine ⟨a i, ?_⟩
  have hm : C (a i) - X i ∈ RingHom.ker (eval₂Hom f x) := by
    rw [ha, RingHom.mem_ker]
    simp
  rw [RingHom.mem_ker, map_sub, eval₂Hom_C, eval₂Hom_X', sub_eq_zero] at hm
  exact hm
