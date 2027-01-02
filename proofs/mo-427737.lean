import OMAStatements.S_mo_427737

/-!
Proof for MathOverflow 427737 (Kim): the map `Sym(S^1) → Sym(T^1)` induced by a smooth
injective graded homomorphism `f : S → T` is smooth and injective.

Outline. Write `M = S^1`, `N = T^1`, `i = f_1 : M → N`, and let `p : F → N` be the canonical
surjection from the free module `F = N →₀ A`. Truncation in degrees `≤ 1` gives `A`-algebra maps
`S → A ⋉ M` and `T → A ⋉ N` into trivial square-zero extensions. The map
`A ⋉ (M × F) → A ⋉ N` induced by `(m, v) ↦ i m + p v` is a surjection of `S`-algebras with
square-zero kernel, so formal smoothness of `T` over `S` lifts the truncation of `T` through it.
The degree one part of the lift is an `A`-linear `j : N → M × F` with `j ∘ i = inl` and
`(i, p) ∘ j = id`. With `j`, `Sym(N)` is a retract, over `Sym(M)`, of the polynomial ring
`Sym(M)[N]`, so it is formally smooth over `Sym(M)`; the retraction `fst ∘ j` of `i` makes `g`
injective. Finite presentation follows because `Sym(M)` is noetherian (`A` is of finite type over
`ℂ` and `M` is finite) and `Sym(N)` is of finite type over it.
-/

section

open DirectSum OMA.S_mo_427737

namespace OMA.H_mo_427737

instance {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Algebra.FiniteType A (SymmetricAlgebra A M) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine ⟨Subalgebra.fg_def.2 ⟨_, s.finite_toSet.image (SymmetricAlgebra.ι A M),
    Algebra.eq_top_iff.2 fun x => ?_⟩⟩
  rw [← Algebra.adjoin_span, Submodule.span_image, hs]
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι m => exact Algebra.subset_adjoin ⟨m, trivial, rfl⟩
  | mul a b ha hb => exact mul_mem ha hb
  | add a b ha hb => exact add_mem ha hb

section SymSmooth

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- `Sym(i) : Sym_A(M) → Sym_A(N)`. -/
noncomputable def symMap (i : M →ₗ[A] N) : SymmetricAlgebra A M →ₐ[A] SymmetricAlgebra A N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι A N).comp i)

theorem symMap_injective (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hr : r ∘ₗ i = LinearMap.id) :
    Function.Injective (symMap i) :=
  have h : (symMap r).comp (symMap i) = AlgHom.id A _ := by
    ext m
    simp [symMap, show r (i m) = m from LinearMap.congr_fun hr m]
  Function.LeftInverse.injective (g := symMap r) (AlgHom.congr_fun h)

theorem symMap_smooth [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Module.Finite A M]
    [Module.Finite A N] (i : M →ₗ[A] N) (j : N →ₗ[A] M × (N →₀ A))
    (h1 : j ∘ₗ i = LinearMap.inl A _ _)
    (h2 : i.coprod (Finsupp.linearCombination A id) ∘ₗ j = LinearMap.id) :
    (symMap i).toRingHom.Smooth := by
  let := (symMap i).toRingHom.toAlgebra
  have : IsScalarTower A (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    .of_algebraMap_eq fun a => ((symMap i).commutes a).symm
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing (SymmetricAlgebra A M) := Algebra.FiniteType.isNoetherianRing A _
  have : Algebra.FiniteType (SymmetricAlgebra A M) (SymmetricAlgebra A N) :=
    .of_restrictScalars_finiteType A _ _
  let f : MvPolynomial N (SymmetricAlgebra A M) →ₐ[SymmetricAlgebra A M] SymmetricAlgebra A N :=
    MvPolynomial.aeval (SymmetricAlgebra.ι A N)
  let β := IsScalarTower.toAlgHom A (SymmetricAlgebra A M) (MvPolynomial N (SymmetricAlgebra A M))
  let c := (β.toLinearMap ∘ₗ SymmetricAlgebra.ι A M).coprod
    (Finsupp.linearCombination A MvPolynomial.X)
  let w := SymmetricAlgebra.lift (c ∘ₗ j)
  have hw : w.comp (symMap i) = β := by
    ext m
    simp [w, c, symMap, show j (i m) = (m, 0) from LinearMap.congr_fun h1 m]
  have hc : (f.restrictScalars A).toLinearMap ∘ₗ c =
      SymmetricAlgebra.ι A N ∘ₗ i.coprod (Finsupp.linearCombination A id) := by
    ext <;> simp [f, c, β, symMap, RingHom.algebraMap_toAlgebra]
  have hf : (f.restrictScalars A).comp w = AlgHom.id A _ := by
    ext n
    exact (congrArg f (SymmetricAlgebra.lift_ι_apply _ n)).trans <|
      (LinearMap.congr_fun hc (j n)).trans <| congrArg (SymmetricAlgebra.ι A N) (LinearMap.congr_fun h2 n)
  let w' : SymmetricAlgebra A N →ₐ[SymmetricAlgebra A M]
      MvPolynomial N (SymmetricAlgebra A M) := { w with commutes' := AlgHom.congr_fun hw }
  exact RingHom.smooth_def.2 ⟨Algebra.FormallySmooth.of_split f ((Ideal.Quotient.mkₐ _ _).comp w')
    (AlgHom.ext fun x => (AlgHom.congr_fun hf x :)), Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end SymSmooth

section Trunc

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (𝒮 : ℕ → Submodule A S)
  [GradedAlgebra 𝒮] (hS0 : Set.range (algebraMap A S) = (𝒮 0 : Set S))
  (hSinj : Function.Injective (algebraMap A S))

/-- The degree zero coefficient. -/
noncomputable def c0 : S →ₗ[A] A :=
  (LinearEquiv.ofInjective (Algebra.linearMap A S) hSinj).symm.toLinearMap ∘ₗ
    (GradedAlgebra.proj 𝒮 0).codRestrict _ fun s => hS0.ge (decompose 𝒮 s 0).2

lemma c0_spec (s : S) : algebraMap A S (c0 𝒮 hS0 hSinj s) = decompose 𝒮 s 0 :=
  (LinearEquiv.ofInjective_symm_apply (f := Algebra.linearMap A S) (h := hSinj) _ :)

variable [Module Aᵐᵒᵖ (𝒮 1)] [IsCentralScalar A (𝒮 1)]

/-- Truncation `S → A ⋉ S^1`, `s ↦ (s_0, s_1)`. -/
noncomputable def trunc : S →ₐ[A] TrivSqZeroExt A (𝒮 1) :=
  AlgHom.ofLinearMap
    ((c0 𝒮 hS0 hSinj).prod ((GradedAlgebra.proj 𝒮 1).codRestrict (𝒮 1) fun _ => SetLike.coe_mem _))
    (TrivSqZeroExt.ext
      (hSinj <| (c0_spec ..).trans <| (decompose_of_mem_same 𝒮 SetLike.GradedOne.one_mem).trans
        (map_one _).symm)
      (Subtype.ext <| decompose_of_mem_ne 𝒮 SetLike.GradedOne.one_mem zero_ne_one))
    fun s t => by
      let c := c0 𝒮 hS0 hSinj
      have h : ∀ s, algebraMap A S (c s) = decompose 𝒮 s 0 := c0_spec 𝒮 hS0 hSinj
      refine TrivSqZeroExt.ext (hSinj ?_) (Subtype.ext ?_)
      · show algebraMap A S (c (s * t)) = algebraMap A S (c s * c t)
        rw [map_mul (algebraMap A S), h, h, h]
        exact map_mul (GradedRing.projZeroRingHom 𝒮) s t
      · show (decompose 𝒮 (s * t) 1 : S) =
          (c s • decompose 𝒮 t 1 + MulOpposite.op (c t) • decompose 𝒮 s 1 : 𝒮 1)
        rw [decompose_mul, coe_mul_apply_eq_sum_antidiagonal]
        simp [Finset.Nat.sum_antidiagonal_succ, Algebra.smul_def, h, mul_comm]

lemma trunc_of_mem_one (m : 𝒮 1) : trunc 𝒮 hS0 hSinj m = TrivSqZeroExt.inr m :=
  TrivSqZeroExt.ext
    (hSinj <| (c0_spec ..).trans <| (decompose_of_mem_ne 𝒮 m.2 one_ne_zero).trans (map_zero _).symm)
    (Subtype.ext <| decompose_of_mem_same 𝒮 m.2)

end Trunc

end OMA.H_mo_427737

theorem OMA.solution : type_of% @OMA.S_mo_427737.main := by
  intro A _ _ _ S T _ _ _ _ 𝒮 𝒯 _ _ hSinj hS0 hTinj hT0 _ _ _ _ f hf _ hfsm
  let : Module Aᵐᵒᵖ (𝒮 1) := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A (𝒮 1) := ⟨fun _ _ => rfl⟩
  let : Module Aᵐᵒᵖ (𝒯 1) := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A (𝒯 1) := ⟨fun _ _ => rfl⟩
  let i := degOne 𝒮 𝒯 f (hf 1)
  let p := Finsupp.linearCombination A (id : 𝒯 1 → 𝒯 1)
  let tS := OMA.H_mo_427737.trunc 𝒮 hS0 hSinj
  let tT := OMA.H_mo_427737.trunc 𝒯 hT0 hTinj
  let τ := (TrivSqZeroExt.map (LinearMap.inl A (𝒮 1) (𝒯 1 →₀ A))).comp tS
  let σ := (TrivSqZeroExt.map i).comp tS
  let := f.toRingHom.toAlgebra
  let := τ.toRingHom.toAlgebra
  let := σ.toRingHom.toAlgebra
  have : Algebra.FormallySmooth S T := hfsm.formallySmooth
  let φ : TrivSqZeroExt A (𝒮 1 × (𝒯 1 →₀ A)) →ₐ[S] TrivSqZeroExt A (𝒯 1) :=
    { TrivSqZeroExt.map (i.coprod p) with
      commutes' := fun s => by
        show TrivSqZeroExt.map (i.coprod p) (τ s) = σ s
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [τ, σ] }
  let tT' : T →ₐ[S] TrivSqZeroExt A (𝒯 1) :=
    { tT with
      commutes' := fun s => by
        show tT (f s) = TrivSqZeroExt.map i (tS s)
        have hd : ∀ n, (decompose 𝒯 (f s) n : T) = f (decompose 𝒮 s n) := fun n =>
          (map_directSumDecompose 𝒮 𝒯 (⟨f.toRingHom, hf _ _⟩ : GradedRingHom 𝒮 𝒯)).symm
        refine TrivSqZeroExt.ext (hTinj ?_) (Subtype.ext ?_)
        · rw [TrivSqZeroExt.fst_map]
          exact (OMA.H_mo_427737.c0_spec ..).trans <| (hd 0).trans <|
            (congrArg f (OMA.H_mo_427737.c0_spec ..).symm).trans (f.commutes _)
        · rw [TrivSqZeroExt.snd_map]
          exact hd 1 }
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨v, hv⟩ := Finsupp.linearCombination_id_surjective A _ x.snd
    exact ⟨(x.fst, 0, v), TrivSqZeroExt.ext (TrivSqZeroExt.fst_map (i.coprod p) _)
      ((TrivSqZeroExt.snd_map (i.coprod p) _).trans <| by simpa using hv)⟩
  have hker : RingHom.ker φ ≤ TrivSqZeroExt.kerIdeal A _ :=
    fun x hx => (TrivSqZeroExt.fst_map (i.coprod p) x).symm.trans (congrArg TrivSqZeroExt.fst hx)
  have hnil : IsNilpotent (RingHom.ker φ) :=
    ⟨2, le_bot_iff.1 <| (Ideal.pow_right_mono hker 2).trans_eq (TrivSqZeroExt.kerIdeal_sq _ _)⟩
  let ψ := Algebra.FormallySmooth.liftOfSurjective tT' φ hφ hnil
  let ψA : T →ₐ[A] TrivSqZeroExt A (𝒮 1 × (𝒯 1 →₀ A)) :=
    { (ψ : T →+* _) with
      commutes' := fun a => (congrArg ψ (f.commutes a).symm).trans <|
        (ψ.commutes _).trans (τ.commutes a) }
  let j := TrivSqZeroExt.sndHom A _ ∘ₗ ψA.toLinearMap ∘ₗ (𝒯 1).subtype
  have h1 : j ∘ₗ i = LinearMap.inl A _ _ := LinearMap.ext fun m => by
    show (ψ (f m)).snd = (m, 0)
    rw [show ψ (f m) = τ m from ψ.commutes _]
    simp [τ, tS, OMA.H_mo_427737.trunc_of_mem_one]
  have h2 : i.coprod p ∘ₗ j = LinearMap.id := LinearMap.ext fun n =>
    (TrivSqZeroExt.snd_map (i.coprod p) (ψ (n : T))).symm.trans <| congrArg TrivSqZeroExt.snd <|
      (Algebra.FormallySmooth.liftOfSurjective_apply tT' φ hφ hnil _).trans
        (OMA.H_mo_427737.trunc_of_mem_one 𝒯 hT0 hTinj n)
  exact ⟨OMA.H_mo_427737.symMap_injective i (LinearMap.fst A _ _ ∘ₗ j)
      (by rw [LinearMap.comp_assoc, h1, LinearMap.fst_comp_inl]),
    OMA.H_mo_427737.symMap_smooth i j h1 h2⟩

end
