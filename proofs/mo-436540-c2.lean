import OMAStatements.S_mo_436540_c2

open TensorProduct MvPolynomial

private def delta {R : Type} [CommRing R] (x : R) : R ⊗[ℤ] R :=
  (1 : R) ⊗ₜ[ℤ] x - x ⊗ₜ[ℤ] (1 : R)

-- The pairing need only be additive. Multipliers keep the common value
-- between g(a) and h(b), even in a noncommutative target.
private theorem agree {R B : Type} [CommRing R] [Ring B] (g h : R →+* B)
    (s : Set (R ⊗[ℤ] R)) (hs : ∀ z ∈ s, ∃ x, delta x = z ∧ g x = h x)
    (x : R) (hx : delta x ∈ Submodule.span (R ⊗[ℤ] R) s) : g x = h x := by
  let F := (LinearMap.mul' ℤ B).comp
    (TensorProduct.map g.toIntAlgHom.toLinearMap h.toIntAlgHom.toLinearMap)
  have pure (a b : R) : F (a ⊗ₜ[ℤ] b) = g a * h b := by
    simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
    <;> rfl
  have kill : ∀ t : R ⊗[ℤ] R, F (t * delta x) = 0 := by
    generalize delta x = w at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl, hy⟩ := hs z hz
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [add_mul, map_add, ha, hb, zero_add]
      | tmul a b =>
        simp only [delta, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          map_sub, pure, map_mul, hy, mul_assoc]
        rw [← map_mul, mul_comm b y, map_mul, sub_self]
    | zero => intro t; simp
    | add a b _ _ ha hb => intro t; rw [mul_add, map_add, ha, hb, zero_add]
    | smul a z _ ih => intro t; rw [smul_eq_mul, ← mul_assoc]; exact ih _
  have e := kill 1
  simp only [one_mul, delta, map_sub, pure, map_one, mul_one, sub_eq_zero] at e
  exact e.symm

theorem OMA.solution : type_of% @OMA.S_mo_436540_c2.main := by
  classical
  intro R _
  rw [← KaehlerDifferential.span_range_eq_ideal]
  change _ ↔ (Submodule.span (R ⊗[ℤ] R) (Set.range (delta (R := R)))).FG
  constructor
  · rintro ⟨n, f, epi⟩
    let s := Set.range fun i : Fin n => delta (f (X i))
    let I := Ideal.span s
    let u : R →+* (R ⊗[ℤ] R) ⧸ I :=
      (Ideal.Quotient.mk I).comp
        (Algebra.TensorProduct.includeRight (R := ℤ)).toRingHom
    let v : R →+* (R ⊗[ℤ] R) ⧸ I :=
      (Ideal.Quotient.mk I).comp
        (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)).toRingHom
    have eq (x : R) : u x = v x ↔ delta x ∈ I :=
      Ideal.Quotient.eq
    have huv : u = v := by
      apply epi
      apply MvPolynomial.ringHom_ext
      · intro z
        exact DFunLike.congr_fun (RingHom.ext_int ((u.comp f).comp C)
          ((v.comp f).comp C)) z
      · intro i
        exact (eq _).mpr (Ideal.subset_span (show delta (f (X i)) ∈ s from ⟨i, rfl⟩))
    refine Submodule.fg_def.mpr ⟨s, Set.finite_range _, le_antisymm ?_ ?_⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨f (X i), rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact (eq x).mp (DFunLike.congr_fun huv x)
  · intro fg
    obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
    let e := Fintype.equivFin (↥s)
    choose y hy using fun z : ↥s => hs z.property
    let f := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => y (e.symm i))
    refine ⟨_, f, ?_⟩
    intro B _ g h hgh
    apply RingHom.ext
    intro x
    apply agree g h (↑s) _ x
    · rw [← he]
      exact Submodule.subset_span ⟨x, rfl⟩
    · intro z hz
      let a : ↥s := ⟨z, hz⟩
      refine ⟨y a, hy a, ?_⟩
      simpa [f] using DFunLike.congr_fun hgh (X (e a))
