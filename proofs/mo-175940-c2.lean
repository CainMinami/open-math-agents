import OMAStatements.S_mo_175940_c2

namespace OMA.S_mo_175940_c2_proof

open Polynomial

universe u

lemma smooth_polynomial (K : Type u) [Field K] : Algebra.Smooth K K[X] :=
  ⟨Algebra.FormallySmooth.of_equiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)),
    Algebra.FinitePresentation.equiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))⟩

lemma finite_quot_span_X (K : Type u) [Field K] :
    Module.Finite K (K[X] ⧸ Ideal.span {(X : K[X])}) := by
  let f : K[X] →ₗ[K] K := (Polynomial.aeval (0 : K)).toLinearMap
  have hf : (Ideal.span {(X : K[X])}).restrictScalars K ≤ LinearMap.ker f := by
    intro p hp
    have hp' : p ∈ Ideal.span {(X : K[X])} := hp
    rw [Ideal.mem_span_singleton] at hp'
    rcases hp' with ⟨q, rfl⟩
    simp [f]
  let g : (K[X] ⧸ Ideal.span {(X : K[X])}) →ₗ[K] K :=
    Submodule.liftQ ((Ideal.span {(X : K[X])}).restrictScalars K) f hf
  let e : (K[X] ⧸ Ideal.span {(X : K[X])}) ≃ₗ[K] K :=
    { toFun := g
      invFun := fun c => Ideal.Quotient.mk _ (C c)
      left_inv := by
        intro q
        refine Quotient.inductionOn' q fun p => ?_
        have hval : g (Ideal.Quotient.mk _ p) = p.eval 0 := by
          change f p = p.eval 0
          simp [f]
        change Ideal.Quotient.mk _ (g (Ideal.Quotient.mk _ p) |> C) = Ideal.Quotient.mk _ p
        rw [hval, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hroot : (C (p.eval 0) - p).IsRoot 0 := by simp
        simpa using dvd_iff_isRoot.mpr hroot
      right_inv := by
        intro c
        change f (C c) = c
        simp [f]
      map_add' := g.map_add
      map_smul' := g.map_smul }
  exact Module.Finite.equiv e.symm

lemma top_equiv_span_X (K : Type u) [Field K] :
    Nonempty ((⊤ : Ideal K[X]) ≃ₗ[K[X]] Ideal.span {(X : K[X])}) := by
  refine ⟨{
    toFun := fun x => ⟨X * x.1, Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩⟩
    invFun := fun y => ⟨Classical.choose (Ideal.mem_span_singleton.mp y.2), Submodule.mem_top⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have hspec := Classical.choose_spec (Ideal.mem_span_singleton.mp
        (Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩ : X * x.1 ∈ Ideal.span {(X : K[X])}))
      exact mul_left_cancel₀ X_ne_zero hspec.symm
    right_inv := by
      intro y
      apply Subtype.ext
      exact (Classical.choose_spec (Ideal.mem_span_singleton.mp y.2)).symm
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [mul_add]
    map_smul' := by
      intro r x
      apply Subtype.ext
      simp [mul_left_comm] }⟩

end OMA.S_mo_175940_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940_c2.main) := by
  intro h
  open OMA.S_mo_175940_c2_proof Polynomial in
  have : Algebra.Smooth (ULift ℚ) (ULift ℚ)[X] := smooth_polynomial (ULift ℚ)
  have h2 := (h (ULift ℚ) (ULift ℚ)[X] Polynomial.not_finite).2
  have heq : (⊤ : Ideal (ULift ℚ)[X]) = Ideal.span {(X : (ULift ℚ)[X])} :=
    h2 ⊤ (Ideal.span {X}) inferInstance (finite_quot_span_X (ULift ℚ)) (top_equiv_span_X (ULift ℚ))
  have h1 : (1 : (ULift ℚ)[X]) ∈ Ideal.span {(X : (ULift ℚ)[X])} := by
    rw [← heq]
    exact Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨q, hq⟩
  have h0 := congrArg (Polynomial.eval 0) hq
  simp at h0
