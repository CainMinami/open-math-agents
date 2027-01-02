import OMAStatements.S_mo_415783_c2
import Mathlib

namespace Pf415783
open CategoryTheory OMA.S_mo_415783_c2 Functor.LaxMonoidal Functor.OplaxMonoidal MonoidalCategory

theorem point (k : Type) [Field k] [IsAlgClosed k] (R : Type) [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Set R) (hS : Algebra.adjoin k S = ⊤) (hc : Cardinal.mk S < Cardinal.mk k) :
    Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have halg : Algebra.IsAlgebraic k (R ⧸ m) := by
    rcases S.finite_or_infinite with hf | hi
    · haveI : Algebra.FiniteType k R := ⟨⟨hf.toFinset, by simpa using hS⟩⟩
      haveI : Algebra.FiniteType k (R ⧸ m) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
      haveI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
      infer_instance
    · by_contra hna
      rw [← Algebra.transcendental_iff_not_isAlgebraic] at hna
      obtain ⟨t, ht⟩ := hna.transcendental
      have h1 : Cardinal.mk k ≤ Module.rank k (R ⧸ m) := by
        simpa using ht.linearIndependent_sub_inv.cardinal_lift_le_rank
      have hsurj : Function.Surjective (MvPolynomial.aeval (Subtype.val : S → R) : MvPolynomial S k →ₐ[k] R) := by
        rw [← AlgHom.range_eq_top, ← hS, Algebra.adjoin_eq_range]
      have h2 : Module.rank k (R ⧸ m) ≤ Module.rank k (MvPolynomial S k) :=
        LinearMap.rank_le_of_surjective
          ((Ideal.Quotient.mkₐ k m).comp (MvPolynomial.aeval (Subtype.val : S → R))).toLinearMap
          ((Ideal.Quotient.mkₐ_surjective k m).comp hsurj)
      haveI : Infinite S := hi.to_subtype
      have h3 : Module.rank k (MvPolynomial S k) = Cardinal.mk S := by
        rw [MvPolynomial.rank_eq_lift, Cardinal.mk_finsupp_nat]
        simp
      rw [h3] at h2
      exact absurd (h1.trans h2) (not_le.2 hc)
  have hb : Function.Bijective (algebraMap k (R ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hb).symm : (R ⧸ m) →ₐ[k] k).comp
    (Ideal.Quotient.mkₐ k m)⟩

section
variable {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)

lemma ext_braided (M N : ModuleCat.{0} R) :
    μ (ModuleCat.extendScalars f) M N ≫ (ModuleCat.extendScalars f).map (β_ M N).hom =
      (β_ _ _).hom ≫ μ (ModuleCat.extendScalars f) N M := by
  have h : (ModuleCat.extendScalars f).map (β_ M N).hom ≫ δ (ModuleCat.extendScalars f) N M =
      δ (ModuleCat.extendScalars f) M N ≫ (β_ _ _).hom := by
    apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
    exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl)
  have h2 := congrArg (fun z => μ (ModuleCat.extendScalars f) M N ≫ z ≫ μ (ModuleCat.extendScalars f) N M) h
  simpa using h2

noncomputable instance : (ModuleCat.extendScalars.{0,0,0} f).Braided where
  braided := ext_braided f

lemma ext_add {M N : ModuleCat.{0} R} (a b : M ⟶ N) : (ModuleCat.extendScalars f).map (a + b) =
    (ModuleCat.extendScalars f).map a + (ModuleCat.extendScalars f).map b := by
  letI := f.toAlgebra
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  ext x
  exact TensorProduct.tmul_add (1 : T) _ _

lemma ext_smul {M N : ModuleCat.{0} R} (r : R) (a : M ⟶ N) : (ModuleCat.extendScalars f).map (r • a) =
    f r • (ModuleCat.extendScalars f).map a := by
  letI := f.toAlgebra
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  ext x
  change (1 : T) ⊗ₜ[R] (r • a.hom x) = f r • ((1 : T) ⊗ₜ[R] (a.hom x))
  rw [TensorProduct.tmul_smul]; rfl

end

noncomputable def baseChange {k : Type} [Field k] {C : Type} [Category.{0} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [SymmetricCategory C] {R : Type} [CommRing R] [Algebra k R]
    (φ : R →ₐ[k] k) (W : FibreFunctor k C R) : FibreFunctor k C k :=
  letI := W.braided
  haveI := W.additive
  haveI : (ModuleCat.extendScalars.{0,0,0} φ.toRingHom).Additive := ⟨fun {_ _ a b} => ext_add _ a b⟩
  { F := W.F ⋙ ModuleCat.extendScalars φ.toRingHom
    braided := inferInstance
    additive := inferInstance
    linear := fun c X Y g => by
      change (ModuleCat.extendScalars φ.toRingHom).map (W.F.map (c • g)) = _
      rw [W.linear, ext_smul]
      have : φ.toRingHom (algebraMap k R c) = algebraMap k k c := φ.commutes c
      rw [this]; rfl
    exact := fun S hS => by
      have h := W.exact S hS
      haveI : Projective (S.map W.F).X₃ := by
        haveI := W.projective S.X₃
        exact (IsProjective.iff_projective (R := R) (W.F.obj S.X₃)).1 inferInstance
      exact ((h.splittingOfProjective).map (ModuleCat.extendScalars φ.toRingHom)).shortExact
    finite := fun X => by
      haveI := W.finite X
      letI := φ.toRingHom.toAlgebra
      exact Module.Finite.base_change R k (W.F.obj X)
    projective := fun X => by infer_instance }

theorem nopoint (k : Type) [Field k] [IsAlgClosed k] :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : Algebra k R) (S : Set R),
      Algebra.adjoin k S = ⊤ ∧ Cardinal.mk S ≤ Cardinal.mk k ∧ IsEmpty (R →ₐ[k] k) := by
  haveI : Infinite k := IsAlgClosed.instInfinite
  refine ⟨FractionRing (Polynomial k), inferInstance, inferInstance, inferInstance, Set.univ,
    Algebra.adjoin_univ _ _, ?_, ⟨fun φ => ?_⟩⟩
  · rw [Cardinal.mk_univ, Cardinal.mk_fractionRing]
    exact (Polynomial.cardinalMk_le_max).trans (by simp)
  · have hinj := (φ : FractionRing (Polynomial k) →+* k).injective
    set t := algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X
    have h : t = algebraMap k _ (φ t) := hinj (φ.commutes (φ t)).symm
    rw [IsScalarTower.algebraMap_apply k (Polynomial k)] at h
    have h2 := IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) h
    exact Polynomial.X_ne_C _ h2

end Pf415783

open Pf415783 in
theorem OMA.solution : type_of% @OMA.S_mo_415783_c2.main := by
  intro k _ _
  refine ⟨?_, nopoint k⟩
  intro C _ _ _ _ _ R _ _ _ S hS hc
  have h := point k R S hS hc
  exact ⟨h, fun ⟨W⟩ => h.elim fun φ => ⟨baseChange φ W⟩⟩
