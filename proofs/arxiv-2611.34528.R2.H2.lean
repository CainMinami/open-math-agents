import OMAReductions.R_arxiv_2611_34528_R2
import Mathlib

/-
# Proof of `arxiv-2611.34528.R2.H2`

Proves that for any smooth `K`-group scheme `A` and any prime `l`, the `l`-torsion fixed-point
set `{σ : Galois K | ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧ galoisAction σ x = x}` is open in
the Krull topology on `Galois K = Field.absoluteGaloisGroup K`, hence Borel-measurable.

For each geometric point `x : Spec (AlgebraicClosure K) ⟶ A.X`, pick an affine open neighborhood
`U ⊆ A.X.left` of the image of the unique point of `Spec (AlgebraicClosure K)`. Since `A.X.hom`
is smooth, it is locally of finite type, so `Γ(A.X.left, U)` is a finitely generated `K`-algebra.
Any `σ ∈ Galois K` fixing the images of finitely many generators of `Γ(A.X.left, U)` fixes the
ring homomorphism `Γ(A.X.left, U) →+* AlgebraicClosure K` and therefore fixes `x`. Thus the
stabilizer of `x` contains the fixing subgroup of a finite subextension of `AlgebraicClosure K / K`,
which is open in the Krull topology. Consequently each stabilizer is open, and their union over
all nontrivial `l`-torsion points is open, hence measurable in `borel (Galois K)`.
-/

namespace Arxiv261134528H2Proof

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open OMA.S_arxiv_2611_34528
open OMA.R_arxiv_2611_34528_R2

private lemma stabilizer_isOpen {K : Type} [Field K] (A : KGroup K)
    (hs : Smooth A.X.hom) (x : Points A) :
    IsOpen {σ : Galois K | galoisAction σ x = x} := by
  classical
  let L := AlgebraicClosure K
  let stab : Subgroup (Galois K) :=
    { carrier := {σ : Galois K | galoisAction σ x = x}
      mul_mem' := fun {a b} ha hb => by
        show galoisAction (a * b) x = x
        rw [galoisAction_mul, hb, ha]
      one_mem' := galoisAction_one_apply x
      inv_mem' := fun {a} ha => by
        show galoisAction a⁻¹ x = x
        calc galoisAction a⁻¹ x
            = galoisAction a⁻¹ (galoisAction a x) := by rw [ha]
          _ = galoisAction (a⁻¹ * a) x := by rw [← galoisAction_mul]
          _ = x := by rw [inv_mul_cancel, galoisAction_one_apply] }
  change IsOpen (stab : Set (Galois K))
  -- Pick the unique point of `Spec (AlgebraicClosure K)` and an affine open `U` containing its image.
  let pt : (geometricPoint K).left := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U, hU, hmem, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x.left.base pt) (U := ⊤) (hxU := trivial)
  have hrange : Set.range x.left.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨q, rfl⟩
    have hq : q = pt := PrimeSpectrum.ext <| eq_bot_iff.mpr fun a ha => by
      by_contra ha0
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr ha0))
    exact ⟨⟨x.left.base q, by rwa [hq]⟩, rfl⟩
  let lift : (geometricPoint K).left ⟶ U := IsOpenImmersion.lift U.ι x.left hrange
  have hlift_fac : lift ≫ U.ι = x.left := IsOpenImmersion.lift_fac U.ι x.left hrange
  -- Obtain the ring homomorphism `φ : Γ(A.X.left, U) ⟶ L`.
  let φ : Γ(A.X.left, U) ⟶ CommRingCat.of L :=
    Spec.homEquiv (lift ≫ hU.isoSpec.hom)
  have hSpec_φ : Spec.map φ = lift ≫ hU.isoSpec.hom := by
    simp [φ]
  -- Smoothness implies `Γ(FieldSpec K, ⊤) ⟶ Γ(A.X.left, U)` is of finite type.
  have hle : U ≤ A.X.hom ⁻¹ᵁ ⊤ := le_top
  have hsmooth_ring : (A.X.hom.appLE ⊤ U hle).hom.Smooth :=
    hs.smooth_appLE (isAffineOpen_top (FieldSpec K)) hU hle
  have hfp_ring : (A.X.hom.appLE ⊤ U hle).hom.FinitePresentation :=
    RingHom.Smooth.finitePresentation hsmooth_ring
  have hft_ring : (A.X.hom.appLE ⊤ U hle).hom.FiniteType := by
    let _ : Algebra Γ(FieldSpec K, ⊤) Γ(A.X.left, U) := (A.X.hom.appLE ⊤ U hle).hom.toAlgebra
    have _ : Algebra.FinitePresentation Γ(FieldSpec K, ⊤) Γ(A.X.left, U) := hfp_ring
    rw [RingHom.FiniteType]
    exact inferInstance
  -- Compose with `ΓSpecIso` to get a finite-type ring hom `ψ : K →+* Γ(A.X.left, U)`.
  let ψCat : CommRingCat.of K ⟶ Γ(A.X.left, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ A.X.hom.appLE ⊤ U hle
  have hft_iso : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv).hom.FiniteType := by
    let _ : Algebra K Γ(FieldSpec K, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv).hom.toAlgebra
    refine ⟨⟨∅, eq_top_iff.mpr fun y _ => ?_⟩⟩
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2 y
    exact hc ▸ Subalgebra.algebraMap_mem _ c
  have hft_ψ : ψCat.hom.FiniteType := hft_ring.comp hft_iso
  -- Show `ψCat ≫ φ = CommRingCat.ofHom (algebraMap K L)`.
  have hcomp_ring : ψCat ≫ φ = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    have hfromTop : Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
        (isAffineOpen_top (FieldSpec K)).fromSpec := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    rw [Spec.map_comp]
    calc Spec.map φ ≫ Spec.map ψCat
        = lift ≫ hU.isoSpec.hom ≫
            (Spec.map (A.X.hom.appLE ⊤ U hle) ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv) := by
          rw [hSpec_φ, Category.assoc, Spec.map_comp]
      _ = lift ≫ hU.isoSpec.hom ≫
            (Spec.map (A.X.hom.appLE ⊤ U hle) ≫ (isAffineOpen_top (FieldSpec K)).fromSpec) := by
          rw [hfromTop]
      _ = lift ≫ hU.isoSpec.hom ≫ (hU.fromSpec ≫ A.X.hom) := by
          rw [IsAffineOpen.SpecMap_appLE_fromSpec A.X.hom (isAffineOpen_top (FieldSpec K)) hU hle]
      _ = lift ≫ (hU.isoSpec.hom ≫ hU.fromSpec) ≫ A.X.hom := by
          simp only [Category.assoc]
      _ = lift ≫ U.ι ≫ A.X.hom := by rw [hU.isoSpec_hom_fromSpec]
      _ = x.left ≫ A.X.hom := by rw [← Category.assoc, hlift_fac]
      _ = (geometricPoint K).hom := x.w
  -- Extract a finite generating set `s` of `Γ(A.X.left, U)` over `K`.
  let _ : Algebra K Γ(A.X.left, U) := ψCat.hom.toAlgebra
  have _ : Algebra.FiniteType K Γ(A.X.left, U) := hft_ψ
  obtain ⟨s, hs_adjoin⟩ := Algebra.FiniteType.out (R := K) (A := Γ(A.X.left, U))
  -- Build the finite subextension `E = K(φ(s))` of `L / K`.
  let T : Finset L := s.image φ.hom
  let E : IntermediateField K L := IntermediateField.adjoin K (T : Set L)
  have _ : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  -- Show `E.fixingSubgroup ≤ stab`.
  have hle_stab : (E.fixingSubgroup : Set (L ≃ₐ[K] L)) ⊆ (stab : Set (Galois K)) := by
    intro σ hσ
    show galoisAction σ x = x
    have hσ_fix : ∀ y ∈ T, σ y = y := by
      intro y hy
      exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ y
        (IntermediateField.subset_adjoin K (T : Set L) hy)
    -- Show `φ ≫ CommRingCat.ofHom σ.toRingHom = φ`.
    have hφ_eq : φ ≫ CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom = φ := by
      ext r
      change σ (φ.hom r) = φ.hom r
      let P : Subalgebra K Γ(A.X.left, U) :=
        { carrier := {r | σ (φ.hom r) = φ.hom r}
          mul_mem' := fun {a b} ha hb => by
            change σ (φ.hom a) = φ.hom a at ha
            change σ (φ.hom b) = φ.hom b at hb
            show σ (φ.hom (a * b)) = φ.hom (a * b)
            rw [map_mul, map_mul, ha, hb]
          one_mem' := by
            show σ (φ.hom 1) = φ.hom 1
            rw [map_one, map_one]
          add_mem' := fun {a b} ha hb => by
            change σ (φ.hom a) = φ.hom a at ha
            change σ (φ.hom b) = φ.hom b at hb
            show σ (φ.hom (a + b)) = φ.hom (a + b)
            rw [map_add, map_add, ha, hb]
          zero_mem' := by
            show σ (φ.hom 0) = φ.hom 0
            rw [map_zero, map_zero]
          algebraMap_mem' := fun c => by
            show σ (φ.hom (ψCat.hom c)) = φ.hom (ψCat.hom c)
            have hc : φ.hom (ψCat.hom c) = algebraMap K L c := by
              have h := congr_arg (fun f : CommRingCat.of K ⟶ CommRingCat.of L => f.hom c) hcomp_ring
              simpa using h
            rw [hc, AlgEquiv.commutes] }
      have hsP : (s : Set Γ(A.X.left, U)) ⊆ (P : Set Γ(A.X.left, U)) := by
        intro r hr
        exact hσ_fix (φ.hom r) (Finset.mem_image_of_mem φ.hom hr)
      have htopP : ⊤ ≤ P := by
        rw [← hs_adjoin]
        exact Algebra.adjoin_le hsP
      exact htopP trivial
    -- Lift ring equality back to `galoisAction σ x = x`.
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom) ≫ x.left = x.left
    calc Spec.map (CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom) ≫ x.left
        = Spec.map (CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom) ≫
            lift ≫ hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι := by
          rw [← hlift_fac, Iso.hom_inv_id_assoc]
      _ = (Spec.map (CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom) ≫ Spec.map φ) ≫
            hU.isoSpec.inv ≫ U.ι := by
          rw [hSpec_φ, Category.assoc, Category.assoc]
      _ = Spec.map (φ ≫ CommRingCat.ofHom (σ : L ≃ₐ[K] L).toRingHom) ≫
            hU.isoSpec.inv ≫ U.ι := by
          rw [← Spec.map_comp]
      _ = Spec.map φ ≫ hU.isoSpec.inv ≫ U.ι := by rw [hφ_eq]
      _ = lift ≫ hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι := by
          rw [hSpec_φ, Category.assoc]
      _ = x.left := by rw [Iso.hom_inv_id_assoc, hlift_fac]
  have hopen_E : IsOpen (E.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
    IntermediateField.fixingSubgroup_isOpen E
  have hnhds : (stab : Set (Galois K)) ∈ nhds (1 : Galois K) :=
    Filter.mem_of_superset (hopen_E.mem_nhds E.fixingSubgroup.one_mem) hle_stab
  exact Subgroup.isOpen_of_mem_nhds stab hnhds

end Arxiv261134528H2Proof

open scoped CategoryTheory.MonObj in
theorem OMA.solution : OMA.R_arxiv_2611_34528_R2.H2 := by
  intro p _ K _ _ _ _ A g _ _ hs _ _ _ _ l _
  have hopen : IsOpen {σ : OMA.S_arxiv_2611_34528.Galois K |
      ∃ x : OMA.S_arxiv_2611_34528.Points A, x ≠ 1 ∧ x ^ l = 1 ∧
        OMA.S_arxiv_2611_34528.galoisAction σ x = x} := by
    have heq : {σ : OMA.S_arxiv_2611_34528.Galois K |
        ∃ x : OMA.S_arxiv_2611_34528.Points A, x ≠ 1 ∧ x ^ l = 1 ∧
          OMA.S_arxiv_2611_34528.galoisAction σ x = x} =
        ⋃ x ∈ {x : OMA.S_arxiv_2611_34528.Points A | x ≠ 1 ∧ x ^ l = 1},
          {σ : OMA.S_arxiv_2611_34528.Galois K | OMA.S_arxiv_2611_34528.galoisAction σ x = x} := by
      ext σ
      simp [Set.mem_iUnion, and_assoc]
    rw [heq]
    exact isOpen_biUnion fun x _ => Arxiv261134528H2Proof.stabilizer_isOpen A hs x
  exact MeasurableSpace.measurableSet_generateFrom hopen
