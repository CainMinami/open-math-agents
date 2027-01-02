import OMAStatements.S_mo_380413_c2
import Mathlib

namespace ZeroDimDef
open OMA.S_mo_380413_c2 TensorProduct IsLocalRing

/-- degree of the reduced ring -/
noncomputable def nu (F C : Type) [Field F] [CommRing C] [Algebra F C] : ℕ :=
  Module.finrank F (C ⧸ nilradical C)

section field
variable {F C D : Type} [Field F] [CommRing C] [Algebra F C] [CommRing D] [Algebra F D]

lemma nu_eq (f : C →ₐ[F] D) (hf : Function.Surjective f) (hk : RingHom.ker f ≤ nilradical C) :
    nu F C = nu F D := by
  let g : C →ₐ[F] D ⧸ nilradical D := (Ideal.Quotient.mkₐ F _).comp f
  have hg : Function.Surjective g := (Ideal.Quotient.mkₐ_surjective F _).comp hf
  have hker : nilradical C = RingHom.ker g := by
    ext x
    have h1 : x ∈ RingHom.ker g ↔ IsNilpotent (f x) := by
      rw [RingHom.mem_ker, ← mem_nilradical]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [h1, mem_nilradical]
    constructor
    · exact fun h => h.map f
    · rintro ⟨n, hn⟩
      have : x ^ n ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_pow, hn]
      obtain ⟨m, hm⟩ := hk this
      exact ⟨n * m, by rw [pow_mul, hm]⟩
  exact ((Ideal.quotientEquivAlgOfEq F hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hg)).toLinearEquiv.finrank_eq

lemma nu_le [Module.Finite F D] : nu F D ≤ Module.finrank F D :=
  LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.mkₐ F (nilradical D)).toLinearMap)
    (Ideal.Quotient.mkₐ_surjective F _)

lemma reduced_of_nu_eq [Module.Finite F D] (h : nu F D = Module.finrank F D) : IsReduced D := by
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (Ideal.Quotient.mkₐ F (nilradical D)).toLinearMap) h.symm).2
    (Ideal.Quotient.mkₐ_surjective F _)
  refine ⟨fun x hx => hi ?_⟩
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hx

lemma nu_of_reduced [IsReduced D] : nu F D = Module.finrank F D := by
  have h : nilradical D = ⊥ := nilradical_eq_zero D
  exact ((Ideal.quotientEquivAlgOfEq F h).trans (AlgEquiv.quotientBot F D)).toLinearEquiv.finrank_eq

lemma unramified_of_reduced [Module.Finite F D] [CharZero F] [IsReduced D] :
    Algebra.FormallyUnramified F D := by
  have : IsArtinianRing D := isArtinian_of_tower F inferInstance
  letI (m : MaximalSpectrum D) : Field (D ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have : Algebra.FormallyEtale F D := (Algebra.FormallyEtale.iff_exists_algEquiv_prod F D).2
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi D).restrictScalars F, fun m => inferInstance⟩
  infer_instance

end field

lemma nu_semilinear {F C F' C' : Type} [Field F] [CommRing C] [Algebra F C] [Field F'] [CommRing C']
    [Algebra F' C'] (σ : F ≃+* F') (φ : C ≃+* C')
    (h : ∀ x, φ (algebraMap F C x) = algebraMap F' C' (σ x)) : nu F C = nu F' C' := by
  have hn : nilradical C' = (nilradical C).map (φ : C →+* C') := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective (φ : C →+* C') φ.surjective]
    constructor
    · intro hy
      exact ⟨φ.symm y, (mem_nilradical.1 hy).map φ.symm, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact (mem_nilradical.1 hx).map φ
  refine Algebra.finrank_eq_of_equiv_equiv σ (Ideal.quotientEquiv _ _ φ hn) ?_
  ext x
  exact congrArg (Ideal.Quotient.mk _) (h x).symm

section family
variable (R A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Flat R A]

instance free_red : Module.Free R (A ⧸ nilradical A) := by
  have : Module.IsTorsionFree R (A ⧸ nilradical A) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_cases hr : r = 0
    · exact Or.inl hr
    refine Or.inr (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    have h1 : r • a ∈ nilradical A := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨n, hn⟩ := h1
    rw [smul_pow] at hn
    exact ⟨n, (smul_eq_zero.1 hn).resolve_left (pow_ne_zero n hr)⟩
  exact Module.free_of_finite_type_torsion_free'

lemma nu_base (F : Type) [Field F] [Algebra R F] :
    nu F (F ⊗[R] A) = nu F (F ⊗[R] (A ⧸ nilradical A)) := by
  refine nu_eq (Algebra.TensorProduct.map (AlgHom.id F F) (Ideal.Quotient.mkₐ R (nilradical A)))
    (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
      (Ideal.Quotient.mkₐ_surjective R _)) ?_
  have h := Algebra.TensorProduct.lTensor_ker (A := F) (Ideal.Quotient.mkₐ R (nilradical A))
    (Ideal.Quotient.mkₐ_surjective R _)
  have h' : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id F F)
      (Ideal.Quotient.mkₐ R (nilradical A))) =
      (RingHom.ker (Ideal.Quotient.mkₐ R (nilradical A))).map
        (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A) := h
  rw [h', Ideal.map_le_iff_le_comap]
  intro x hx
  have hx' : x ∈ nilradical A := Ideal.Quotient.eq_zero_iff_mem.1 hx
  exact (mem_nilradical.1 hx').map (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A)

lemma nu_special_le :
    nu (ResidueField R) (SpecialFibre R A) ≤ Module.finrank R (A ⧸ nilradical A) := by
  rw [nu_base, ← Module.finrank_baseChange (R := ResidueField R)]
  exact nu_le

lemma nu_generic :
    nu (FractionRing R) (GenericFibre R A) = Module.finrank R (A ⧸ nilradical A) := by
  have : IsReduced (A ⧸ nilradical A) := Ideal.isRadical_iff_quotient_reduced _ |>.1
    (Ideal.radical_isRadical _)
  letI : Algebra (A ⧸ nilradical A) (FractionRing R ⊗[R] (A ⧸ nilradical A)) :=
    Algebra.TensorProduct.rightAlgebra
  have : IsReduced (FractionRing R ⊗[R] (A ⧸ nilradical A)) :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (A ⧸ nilradical A) (nonZeroDivisors R))
      _ inferInstance
  rw [nu_base, nu_of_reduced, Module.finrank_baseChange]

lemma etale_of_eq [CharZero (ResidueField R)]
    (h : nu (ResidueField R) (SpecialFibre R A) = Module.finrank R (A ⧸ nilradical A)) :
    Algebra.Etale R (A ⧸ nilradical A) := by
  rw [nu_base, ← Module.finrank_baseChange (R := ResidueField R)] at h
  have hr := reduced_of_nu_eq h
  have hu := unramified_of_reduced (F := ResidueField R) (D := ResidueField R ⊗[R] (A ⧸ nilradical A))
  letI : Algebra (A ⧸ nilradical A) (ResidueField R ⊗[R] (A ⧸ nilradical A)) :=
    Algebra.TensorProduct.rightAlgebra
  have h1 : Subsingleton (ResidueField R ⊗[R] Ω[(A ⧸ nilradical A)⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R (ResidueField R) (A ⧸ nilradical A)
      (ResidueField R ⊗[R] (A ⧸ nilradical A))).toEquiv.subsingleton
  have hf : Module.Finite R Ω[(A ⧸ nilradical A)⁄R] := Module.Finite.trans (A ⧸ nilradical A) _
  have h2 : (⊥ : Submodule R Ω[(A ⧸ nilradical A)⁄R]) = ⊤ :=
    IsLocalRing.map_tensorProduct_mk_eq_top.1 (Subsingleton.elim _ _)
  have h3 : Algebra.FormallyUnramified R (A ⧸ nilradical A) :=
    ⟨(Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h2)⟩
  have : Algebra.FinitePresentation R (A ⧸ nilradical A) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

end family

end ZeroDimDef

theorem OMA.solution : type_of% @OMA.S_mo_380413_c2.main := by
  intro R A _ _ _ _ _ _ _ _ H
  let b : ℕ → ℕ := fun i => Module.finrank (R i) (A i ⧸ nilradical (A i))
  have hs : ∀ i, b i = ZeroDimDef.nu (IsLocalRing.ResidueField (R (i + 1)))
      (OMA.S_mo_380413_c2.SpecialFibre (R (i + 1)) (A (i + 1))) := by
    intro i
    obtain ⟨σ, φ, h⟩ := H i
    rw [← ZeroDimDef.nu_semilinear σ φ h, ZeroDimDef.nu_generic]
  have hr : ∀ i, Module.finrank (R i) (A i) = Module.finrank (R 0) (A 0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨σ, φ, h⟩ := H i
      have h1 := Algebra.finrank_eq_of_equiv_equiv σ φ (by ext x; exact (h x).symm)
      rw [Module.finrank_baseChange, Module.finrank_baseChange] at h1
      rw [← h1, ih]
  have hmono : Monotone b := monotone_nat_of_le_succ fun i => by
    rw [hs i]; exact ZeroDimDef.nu_special_le _ _
  have hb : ∀ i, b i ≤ Module.finrank (R 0) (A 0) := by
    intro i
    rw [← hr i]
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.mkₐ (R i) (nilradical (A i))).toLinearMap)
      (Ideal.Quotient.mkₐ_surjective (R i) _)
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, N ≤ i → b i = b N := by
    have hfin : (Set.range b).Finite := (Set.finite_Iic (Module.finrank (R 0) (A 0))).subset
      (by rintro _ ⟨i, rfl⟩; exact hb i)
    obtain ⟨_, ⟨N, rfl⟩, hmax⟩ := hfin.exists_maximal (Set.range_nonempty b)
    exact ⟨N, fun i hi => le_antisymm (hmax ⟨i, rfl⟩ (hmono hi)) (hmono hi)⟩
  refine ⟨N + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  apply ZeroDimDef.etale_of_eq
  rw [← hs j, hN j (by omega), ← hN (j + 1) (by omega)]
