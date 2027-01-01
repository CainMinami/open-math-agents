import OMAStatements.S_mo_30838_c2

/-!
在有限仿射覆盖的每一片上分解零理想。对于准素分量 Q，在其根理想处局部化
再模掉 Q 的扩张，所得单点概形到 X 的概形论像给出一个全局闭子概形。
所有片产生的分量一起使用即可，因而无须在重叠处匹配各片的分解。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_30838_c2

namespace OMA.S_mo_30838_c2

private lemma pointRing {A : Type} [CommRing A] (Q : Ideal A) (hQ : Q.IsPrimary) :
    ∃ (B : CommRingCat.{0}) (g : A →+* B),
      RingHom.ker g = Q ∧ Nontrivial B ∧ ∀ b : B, IsUnit b ∨ IsNilpotent b := by
  have : Q.radical.IsPrime := Ideal.isPrime_radical hQ
  let M := Q.radical.primeCompl
  let L := Localization.AtPrime Q.radical
  let J := Q.map (algebraMap A L)
  let g := (Ideal.Quotient.mk J).comp (algebraMap A L)
  have hg : RingHom.ker g = Q := by
    unfold g
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact IsLocalization.under_map_of_isPrimary_disjoint M L hQ
      (Set.disjoint_left.mpr fun _ ha hb ↦ ha (Ideal.le_radical hb))
  have : Nontrivial (L ⧸ J) := by
    by_contra! h
    apply (Ideal.isPrimary_iff.mp hQ).1
    rw [← hg, eq_top_iff]
    exact fun _ _ ↦ RingHom.mem_ker.mpr (Subsingleton.elim _ _)
  refine ⟨CommRingCat.of (L ⧸ J), g, hg, inferInstance, ?_⟩
  intro b
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj M y
  have he : Ideal.Quotient.mk J y * g s = g r := by
    change _ * Ideal.Quotient.mk J (algebraMap A L s) = Ideal.Quotient.mk J _
    rw [← map_mul, e]
  have hs : IsUnit (g s) := (IsLocalization.map_units L s).map (Ideal.Quotient.mk J)
  by_cases hr : r ∈ Q.radical
  · obtain ⟨n, hn⟩ := hr
    right
    refine ⟨n, ?_⟩
    rw [← hg, RingHom.mem_ker, map_pow, ← he, mul_pow] at hn
    exact (hs.pow n).mul_left_eq_zero.mp hn
  · left
    refine isUnit_of_mul_isUnit_left (y := g s) ?_
    rw [he]
    exact (IsLocalization.map_units L (⟨r, hr⟩ : M)).map (Ideal.Quotient.mk J)

private lemma onePoint (B : CommRingCat.{0}) (hB : ∀ b : B, IsUnit b ∨ IsNilpotent b) :
    Subsingleton (Spec B) := by
  change Subsingleton (PrimeSpectrum B)
  constructor
  intro p q
  apply PrimeSpectrum.ext
  ext x
  rcases hB x with hx | ⟨n, hn⟩
  · exact iff_of_false
      (fun h ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h hx))
      (fun h ↦ q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem h hx))
  · exact iff_of_true (p.isPrime.mem_of_pow_mem n (hn.symm ▸ p.asIdeal.zero_mem))
      (q.isPrime.mem_of_pow_mem n (hn.symm ▸ q.asIdeal.zero_mem))

/-- 像中的每个非空开集都含有稠密像点，且其截面环单射到单点概形的全局截面环。 -/
private lemma imagePrimary {X : Scheme.{0}} {B : CommRingCat.{0}} [Nontrivial B]
    (hB : ∀ b : B, IsUnit b ∨ IsNilpotent b) (f : Spec B ⟶ X) :
    Primary f.image := by
  have : Subsingleton (Spec B) := onePoint B hB
  have : QuasiCompact f := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (Spec B))
  constructor
  · rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set f.image)
    have hr : Set.range f.toImage = {f.toImage p} := by
      ext x
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ congrArg f.toImage (Subsingleton.elim z p),
        fun h ↦ ⟨p, (Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [← f.toImage.denseRange.closure_eq, hr]
    exact isIrreducible_singleton.closure
  intro U hU
  refine ⟨inferInstance, ?_⟩
  have eqTop : f.toImage ⁻¹ᵁ U = ⊤ := by
    obtain ⟨q, hq⟩ := f.toImage.denseRange.exists_mem_open U.isOpen
      (Set.nonempty_coe_sort.mp hU)
    exact top_unique fun z _ ↦ (Subsingleton.elim q z) ▸ hq
  have dichotomy : ∀ y : Γ(Spec B, f.toImage ⁻¹ᵁ U), IsUnit y ∨ IsNilpotent y := by
    rw [eqTop]
    intro y
    let e := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
    simpa only [RingEquiv.symm_apply_apply] using
      (hB (e y)).imp (fun h ↦ h.map e.symm) (fun h ↦ h.map e.symm)
  have hinj : Function.Injective (f.toImage.app U) :=
    TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
      (F := f.image.sheaf) f.toImage.c U (fun x _ ↦ f.stalkFunctor_toImage_injective x)
  intro a b hb hab
  rcases dichotomy (f.toImage.app U a) with ha | ⟨n, hn⟩
  · exfalso
    apply hb
    apply hinj
    rw [map_zero, ← ha.mul_right_eq_zero, ← map_mul, hab, map_zero]
  · exact ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩

private lemma kerPostIso {R S T : CommRingCat.{0}} (a : R ⟶ S) (e : S ⟶ T) [IsIso e] :
    RingHom.ker (a ≫ e).hom = RingHom.ker a.hom :=
  RingHom.ker_comp_of_injective a.hom (ConcreteCategory.bijective_of_isIso e).1

private lemma kerSpec {R B T : CommRingCat.{0}} (φ : R ⟶ B) (e : Γ(Spec B, ⊤) = T) :
    RingHom.ker ((φ ≫ (Scheme.ΓSpecIso B).inv) ≫ eqToHom e).hom = RingHom.ker φ.hom := by
  rw [kerPostIso, kerPostIso]

private lemma liftPrimary {X : Scheme.{0}} (U : X.affineOpens)
    (Q : Ideal Γ(X, U)) (hQ : Q.IsPrimary) :
    ∃ I : X.IdealSheafData, Primary I.subscheme ∧ I.ideal U ≤ Q := by
  obtain ⟨B, g, hg, hne, hB⟩ := pointRing Q hQ
  let φ : Γ(X, U) ⟶ B := CommRingCat.ofHom g
  have hU : IsAffineOpen U.val := U.property
  let f := Spec.map φ ≫ hU.fromSpec
  refine ⟨f.ker, imagePrimary hB f, (f.ideal_ker_le U).trans ?_⟩
  rw [← hg]
  change RingHom.ker ((Spec.map φ ≫ hU.fromSpec).app U.1).hom ≤ RingHom.ker φ.hom
  rw [Scheme.Hom.comp_app, hU.fromSpec_app_self, Category.assoc,
    (Spec.map φ).naturality, ← Category.assoc, ← Scheme.Hom.appTop]
  erw [← Scheme.ΓSpecIso_inv_naturality φ, Quiver.Hom.unop_op, eqToHom_map, kerSpec φ]
  simp only [hU.fromSpec_preimage_self]

private lemma finiteFamily (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X] :
    ∃ (ι : Type) (_ : Finite ι) (I : ι → X.IdealSheafData),
      (∀ i, Primary (I i).subscheme) ∧ (⨅ i, I i) = ⊥ := by
  classical
  obtain ⟨S, hS, htop⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  have : Finite S := hS
  have localDecomp (i : S) :
      ∃ s : Finset (Ideal Γ(X, i.val)), s.inf id = ⊥ ∧ ∀ Q ∈ s, Ideal.IsPrimary Q := by
    have : IsNoetherianRing Γ(X, i.val) := IsLocallyNoetherian.component_noetherian i.val
    obtain ⟨s, hs, hp⟩ := Submodule.isLasker Γ(X, i.val) Γ(X, i.val) ⊥
    exact ⟨s, hs, fun _ h ↦ hp h⟩
  choose s hs hp using localDecomp
  let ι := Σ i : S, ↥(s i)
  have lift (j : ι) : ∃ I : X.IdealSheafData, Primary I.subscheme ∧ I.ideal j.1.val ≤ j.2.val :=
    liftPrimary j.1.val j.2.val (hp j.1 _ j.2.property)
  choose I hI hle using lift
  refine ⟨ι, inferInstance, I, hI, eq_bot_iff.mpr ?_⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : S ↦ i.val)
    (by rwa [iSup_subtype, eq_comm])
  intro i
  change _ ≤ (⊥ : Ideal Γ(X, i.val))
  rw [← hs i]
  apply Finset.le_inf
  intro Q hQ
  let j : ι := ⟨i, Q, hQ⟩
  exact ((Scheme.IdealSheafData.le_def.mp (iInf_le I j)) i.val).trans (hle j)

private lemma cover {X : Scheme.{0}} {ι : Type} [Finite ι]
    (I : ι → X.IdealSheafData) (hI : (⨅ i, I i) = ⊥) :
    ⋃ i, Set.range (I i).subschemeι = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨U, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨V, hV⟩
  have hz : (⨅ i, (I i).ideal W) = ⊥ := by
    have h := congrArg (fun J : X.IdealSheafData ↦ J.ideal W) hI
    simpa only [Scheme.IdealSheafData.ideal_iInf, iInf_apply,
      Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using h
  have hx : x ∈ X.zeroLocus (U := W.1) ↑(⨅ i, (I i).ideal W) := by rw [hz]; simp
  rw [Scheme.zeroLocus_iInf] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hx.resolve_right (fun h ↦ h hxV))
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact (Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hxV).mpr hi

private lemma sections {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {ι : Type} [Finite ι] (I : ι → X.IdealSheafData) (hI : (⨅ i, I i) = ⊥) (U : X.Opens) :
    Function.Injective ((Sigma.desc fun i ↦ (I i).subschemeι).app U) := by
  let Y := fun i ↦ (I i).subscheme
  let f : ∀ i, Y i ⟶ X := fun i ↦ (I i).subschemeι
  let φ := Sigma.desc f
  have : ∀ i, CompactSpace (Y i) :=
    fun i ↦ QuasiCompact.compactSpace_of_compactSpace (I i).subschemeι
  have : CompactSpace (∐ Y : Scheme.{0}) := (sigmaMk Y).compactSpace
  have : IsSchemeTheoreticallyDominant φ := by
    constructor
    apply eq_bot_iff.mpr
    rw [← hI]
    apply le_iInf
    intro i
    have h := (Sigma.ι Y i).le_ker_comp φ
    rw [show Sigma.ι Y i ≫ φ = (I i).subschemeι from Sigma.ι_desc f i,
      Scheme.IdealSheafData.ker_subschemeι] at h
    exact h
  exact φ.app_injective U

end OMA.S_mo_30838_c2

theorem OMA.solution : type_of% @OMA.S_mo_30838_c2.main := by
  intro X hX
  obtain ⟨ι, hι, I, hp, hI⟩ := finiteFamily X
  refine ⟨ι, hι, fun i ↦ (I i).subscheme, fun i ↦ (I i).subschemeι,
    fun i ↦ ⟨inferInstance, hp i⟩, ?_, sections I hI⟩
  exact Surjective.sigmaDesc_of_union_range_eq_univ (cover I hI)
