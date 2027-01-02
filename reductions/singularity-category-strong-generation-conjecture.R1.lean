import OMAStatements.S_singularity_category_strong_generation_conjecture

-- Reduction singularity-category-strong-generation-conjecture.R1 of Can a proper nonzero thick subcategory of the singularity category be strongly generated?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_singularity_category_strong_generation_conjecture_R1

/-!
We reduce to two questions about finitely generated modules over countable local rings.

* H1 asks for unbounded extension length when the residue field is missing.  To read
  it, take B 0 to be the additive closure of projectives and syzygies of A.  Form
  B (j+1) by extensions of objects of B 0 by objects of B j, allowing sums and
  summands.  U also permits passage back from a syzygy.  Any classes satisfying
  these rules and missing a member of P at the last stage suffice.
* H2 concerns localization at p.  The intended Q consists of modules having a high
  syzygy in the additive closure of the localized P.  The last clause asks for
  clearing denominators on a syzygy.  W permits any system closed under taking
  kernels of projective surjections.

The proof has three parts.  We use integrality of individual endomorphisms, obtained
by lifting fractions sufficiently far along a resolution, to find an obstructing
prime.  We then lift a uniform bound through the quotient and pass from triangles
to short exact sequences.  Finally we descend the entire obstruction to a countable
ring by keeping witnesses for finite diagrams.  The last argument applies H2 and H1.

The scalar triangle argument uses the idea of Mifune, arXiv:2612.27638, Lemma 4.7.
The residue field and localization questions are motivated by Sections 4 and 5.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
universe w v u

/-- A finite-module growth problem at the closed point. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Countable R]
    (A : FGModuleCat.{0} R) (P D : ObjectProperty (FGModuleCat.{0} R)),
    (∀ Q ∈ [P,D], Q.IsStableUnderRetracts ∧ (∀ X, Projective X → Q X) ∧
      ∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact →
        (Q S.X₁ → Q S.X₃ → Q S.X₂) ∧ (Q S.X₁ → Q S.X₂ → Q S.X₃) ∧
        (Q S.X₂ → Q S.X₃ → Q S.X₁)) →
    P A → ¬ D A → ¬ P (FGModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) →
    ∀ n : ℕ, ∃ (B : ℕ → ObjectProperty (FGModuleCat.{0} R)) (U : ObjectProperty (FGModuleCat.{0} R)),
      (∀ j, (B j).IsStableUnderRetracts) ∧ U.IsStableUnderRetracts ∧ B 0 A ∧
      (∀ j X, Projective X → B j X) ∧ (∀ j X Y, B j X → B j Y → B j (X ⊞ Y)) ∧
      (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact →
        (Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) ∧
        (∀ j, B j S.X₁ → B 0 S.X₃ → B (j+1) S.X₂) ∧
        (Projective S.X₂ → U S.X₁ → U S.X₃)) ∧ B n ≤ U ∧ ¬ P ≤ U

/-- Localize thick module classes, allowing descent along projective resolutions. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Countable R]
    (p : Ideal R) [p.IsPrime],
    ∃ (K : Type) (_ : CommRing K) (_ : IsNoetherianRing K) (_ : IsLocalRing K) (_ : Countable K)
      (F : FGModuleCat.{0} R ⥤ FGModuleCat.{0} K) (_ : F.Additive),
      (∀ X, Projective X → Projective (F.obj X)) ∧
      (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact → (S.map F).ShortExact) ∧
      Nonempty (F.obj (FGModuleCat.of R (R ⧸ p)) ≅
        FGModuleCat.of K (K ⧸ IsLocalRing.maximalIdeal K)) ∧
      ∀ P : ObjectProperty (FGModuleCat.{0} R),
        P.IsStableUnderRetracts → (∀ X, Projective X → P X) →
        (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact →
          (P S.X₁ → P S.X₃ → P S.X₂) ∧ (P S.X₁ → P S.X₂ → P S.X₃) ∧
          (P S.X₂ → P S.X₃ → P S.X₁)) →
        ∃ Q : ObjectProperty (FGModuleCat.{0} K), Q.IsStableUnderRetracts ∧
        (∀ X, Projective X → Q X) ∧
        (∀ S : ShortComplex (FGModuleCat.{0} K), S.ShortExact →
          (Q S.X₁ → Q S.X₃ → Q S.X₂) ∧ (Q S.X₁ → Q S.X₂ → Q S.X₃) ∧
          (Q S.X₂ → Q S.X₃ → Q S.X₁)) ∧
        (∀ X, P X → Q (F.obj X)) ∧
        (∀ U : ObjectProperty (FGModuleCat.{0} K), U.IsStableUnderRetracts →
          (∀ X, P X → U (F.obj X)) →
          (∀ S : ShortComplex (FGModuleCat.{0} K), S.ShortExact → Projective S.X₂ →
            U S.X₁ → U S.X₃) → Q ≤ U) ∧
        ∀ (X) (W : ObjectProperty (FGModuleCat.{0} R)), W X →
          (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact → Projective S.X₂ →
            W S.X₃ → W S.X₁) → Q (F.obj X) →
          ∃ Y, W Y ∧ ∃ s : R, s ∉ p ∧ ∃ Z, P Z ∧ ∃ (a : Y ⟶ Z) (b : Z ⟶ Y), s • 𝟙 Y = a ≫ b

/-! ### Endomorphisms, scalar triangles and the prime obstruction -/

namespace LiftEnd

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory

omit [HasDerivedCategory C] in
open HomologicalComplex in
/-- A cover of cycles gives an epimorphism on cohomology. -/
lemma epiSingle {K : CochainComplex C ℤ} (i : ℤ) {A : C} (π : A ⟶ K.cycles i) [Epi π] :
    ∃ f : (CochainComplex.singleFunctor C i).obj A ⟶ K, Epi (homologyMap f i) := by
  let f := mkHomFromSingle (K := K) (π ≫ K.iCycles i)
    (fun j _ => by rw [Category.assoc, iCycles_d, comp_zero])
  refine ⟨f,?_⟩
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) i).obj A
  let e := singleObjXSelf (ComplexShape.up ℤ) i A
  let l := S.liftCycles e.inv (i+1) (by simp) (by
    exact (isZero_single_obj_X _ _ _ _ (by omega)).eq_of_tgt _ _)
  have hl : l ≫ cyclesMap f i = π := by
    apply (cancel_mono (K.iCycles i)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc]
    dsimp [l,f]
    rw [liftCycles_i, mkHomFromSingle_f]
    exact e.inv_hom_id_assoc _
  have h1 : Epi (cyclesMap f i) := epi_of_epi_fac hl
  exact epi_of_epi_fac (homologyπ_naturality f i)

lemma coverCoh (X : DerivedCategory C) (i : ℤ) (p : C → Prop)
    (hp : ∀ Y : C, ∃ A : C, p A ∧ ∃ f : A ⟶ Y, Epi f) :
    ∃ A : C, p A ∧ ∃ f : (singleFunctor C i).obj A ⟶ X,
      Epi ((homologyFunctor C i).map f) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  obtain ⟨A,hA,π,hπ⟩ := hp (K.cycles i)
  obtain ⟨f,hf⟩ := epiSingle i π
  let α := homologyFunctorFactors C i
  have h : Epi ((homologyFunctor C i).map (Q.map f)) := by
    change Epi ((Q ⋙ homologyFunctor C i).map f)
    rw [← NatIso.naturality_1 α.symm f]
    have : Epi ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).map f) := hf
    infer_instance
  refine ⟨A,hA,(singleFunctorIsoCompQ C i).hom.app A ≫ Q.map f ≫ e.hom,?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

lemma coneBounds {X Z : DerivedCategory C} (i lo : ℤ) (A : C)
    (h₁ : X.IsLE i) (h₂ : X.IsGE lo) (hlt : lo < i)
    {a : (singleFunctor C i).obj A ⟶ X} {b : X ⟶ Z} {c : Z ⟶ _}
    (ht : Triangle.mk a b c ∈ distTriang (DerivedCategory C))
    (ha : Epi ((homologyFunctor C i).map a)) :
    Z.IsLE (i-1) ∧ Z.IsGE lo := by
  constructor
  · refine (isLE_iff _ _).mpr fun j hj => ?_
    apply (HomologySequence.exact₃ _ ht j (j+1)).isZero_X₂
    · rcases lt_or_eq_of_le (show i ≤ j by omega) with hij | rfl
      · exact (X.isZero_of_isLE i j hij).eq_of_src _ _
      · exact (HomologySequence.exact₂ _ ht i).epi_f_iff.mp ha
    · exact (((singleFunctor C i).obj A).isZero_of_isLE i (j+1) (by omega)).eq_of_tgt _ _
  · refine (isGE_iff _ _).mpr fun j hj => ?_
    apply (HomologySequence.exact₃ _ ht j (j+1)).isZero_X₂
    · exact (X.isZero_of_isGE lo j hj).eq_of_src _ _
    · exact (((singleFunctor C i).obj A).isZero_of_isGE i (j+1) (by omega)).eq_of_tgt _ _

/-- No map from an earlier projective summand reaches a sufficiently
far left object. -/
lemma projectiveVanishing {P : C} [Projective P] {Y : DerivedCategory C}
    {i n : ℤ} (hlt : n < i) (hy : Y.IsLE n) (f : (singleFunctor C i).obj P ⟶ Y) :
    f = 0 := by
  obtain ⟨L,hL,⟨e⟩⟩ := Y.exists_iso_Q_obj_of_isLE n
  let d := (singleFunctorIsoCompQ C i).app P
  apply (cancel_mono e.hom).mp
  apply (cancel_epi d.inv).mp
  rw [zero_comp, comp_zero]
  exact from_singleFunctor_obj_eq_zero_of_projective (P := P) (L := L) (i := i) _ n hlt

section
variable (p : C → Prop) (hp : ∀ Y : C, ∃ A : C, p A ∧ ∃ f : A ⟶ Y, Epi f)
    (hproj : ∀ A, p A → Projective A)
    (P : ObjectProperty (DerivedCategory.Bounded C)) [P.IsTriangulated]
    (hP : ∀ A, p A → ∀ i, P ((⟨(DerivedCategory.singleFunctor C i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C)))

include hp hproj hP in
lemma approximate (lo : ℤ) (d : ℕ) (X : DerivedCategory.Bounded C)
    (hlo : X.obj.IsGE lo) (hhi : X.obj.IsLE (lo + d)) :
    ∃ U : DerivedCategory.Bounded C, U.obj.IsGE lo ∧ U.obj.IsLE lo ∧
      ∃ v : X ⟶ U, P.trW v ∧
        ∀ Y : DerivedCategory.Bounded C, Y.obj.IsLE lo →
          ∀ f : X ⟶ Y, ∃ g : U ⟶ Y, f = v ≫ g := by
  induction d generalizing X with
  | zero =>
    exact ⟨X,hlo,by simpa using hhi,𝟙 X,P.trW.id_mem X,
      fun _ _ f => ⟨f,(Category.id_comp _).symm⟩⟩
  | succ d ih =>
    let i : ℤ := lo + (d+1 : ℕ)
    have hlt : lo < i := by dsimp [i]; omega
    obtain ⟨A,hA,φ,hφ⟩ := coverCoh X.obj i p hp
    let a : (⟨(DerivedCategory.singleFunctor C i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C) ⟶ X := ObjectProperty.homMk φ
    obtain ⟨Z,b,c,ht⟩ := distinguished_cocone_triangle a
    have ht' := (ObjectProperty.ι (DerivedCategory.TStructure.t (C := C)).bounded).map_distinguished _ ht
    rw [Functor.mapTriangle_obj] at ht'
    obtain ⟨hZ,hZ'⟩ := coneBounds i lo A hhi hlo hlt ht' hφ
    have hz : Z.obj.IsLE (lo + d) := by
      rw [show lo + (d:ℤ) = i-1 by dsimp [i]; omega]
      exact hZ
    obtain ⟨U,h₁,h₂,v,hv,hu⟩ := ih Z hZ' hz
    have hb : P.trW b := (P.trW_iff' b).mpr ⟨_,a,c,ht,hP A hA i⟩
    refine ⟨U,h₁,h₂,b ≫ v,P.trW.comp_mem _ _ hb hv,?_⟩
    intro Y hy f
    have : Projective A := hproj A hA
    have hnil : a ≫ f = 0 := by
      apply ObjectProperty.hom_ext
      exact projectiveVanishing (P := A) hlt hy (φ ≫ f.hom)
    obtain ⟨g,hg⟩ : ∃ g, f = b ≫ g := Triangle.yoneda_exact₂ _ ht f hnil
    obtain ⟨k,hk⟩ := hu Y hy g
    exact ⟨k,by rw [hg,hk,Category.assoc]⟩
end

lemma vanishing (K : CochainComplex C ℤ) (a b : ℤ)
    (hK : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hP : ∀ i, Projective (K.X i)) {Y : DerivedCategory C} {n : ℤ}
    (hn : n < a) (hy : Y.IsLE n) (f : Q.obj K ⟶ Y) : f = 0 := by
  have : K.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
    hK i (Or.inr hi)
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K b
  obtain ⟨L,hL,⟨e⟩⟩ := Y.exists_iso_Q_obj_of_isLE n
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  obtain ⟨g,hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (K := K)
    (L := (HomotopyCategory.quotient _ _).obj L)).2 (f ≫ e.hom)
  obtain ⟨φ,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hh : φ = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i < a
    · exact (hK i (Or.inl hi)).eq_of_src _ _
    · exact (L.isZero_of_isStrictlyLE n i (by omega)).eq_of_tgt _ _
  rw [hh,Functor.map_zero,Functor.map_zero] at hg
  exact hg.symm

section
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w} (FGModuleCat.{u} R)]

omit [HasDerivedCategory (FGModuleCat.{u} R)] in
lemma fgCover (Y : FGModuleCat.{u} R) :
    ∃ A : FGModuleCat.{u} R, Module.Projective R A ∧ ∃ f : A ⟶ Y, Epi f := by
  obtain ⟨n,π,hπ⟩ := Module.Finite.exists_fin' R Y
  let A := FGModuleCat.of R (Fin n → R)
  let f : A ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom π)
  refine ⟨A, inferInstanceAs (Module.Projective R (Fin n → R)),f,?_⟩
  have : Epi ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map f) :=
    (ModuleCat.epi_iff_surjective _).mpr hπ
  exact Functor.epi_of_epi_map (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)) this

omit [HasDerivedCategory (FGModuleCat.{u} R)] in
/-- The projective lifting argument from the definition of the perfect subcategory. -/
lemma fgProj (A : FGModuleCat.{u} R) (ha : Module.Projective R A) : Projective A := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hs : Function.Surjective e.hom.hom :=
    (ModuleCat.epi_iff_surjective _).1
      (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map e)))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom hs
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), by ext x; exact LinearMap.congr_fun hg x⟩

omit [HasDerivedCategory (FGModuleCat.{u} R)] in
lemma finiteEnd (A : FGModuleCat.{u} R) : Module.Finite R (A ⟶ A) := by
  let φ : (A ⟶ A) →ₗ[R] (A →ₗ[R] A) :=
    { toFun := fun f => f.hom.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ (fun _ _ h =>
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext h))

lemma finiteU (U : DerivedCategory.Bounded (FGModuleCat.{u} R)) (n : ℤ)
    (h₁ : U.obj.IsGE n) (h₂ : U.obj.IsLE n) : Module.Finite R (End U) := by
  obtain ⟨A,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE U.obj n
  let F := singleFunctor (FGModuleCat.{u} R) n
  have := finiteEnd R A
  have h : Module.Finite R (F.obj A ⟶ F.obj A) :=
    Module.Finite.of_surjective (F.mapLinearMap R (X := A) (Y := A)) F.map_surjective
  let i := (DerivedCategory.TStructure.t (C := FGModuleCat.{u} R)).bounded.ι
  let φ : (U ⟶ U) →ₗ[R] (F.obj A ⟶ F.obj A) :=
    (Linear.leftComp R _ e.inv).comp ((Linear.rightComp R _ e.hom).comp
      (i.mapLinearMap R (X := U) (Y := U)))
  refine Module.Finite.of_injective φ ?_
  intro f g hfg
  exact i.map_injective ((cancel_mono e.hom).mp ((cancel_epi e.inv).mp hfg))
end

section
variable {D E : Type*} [Category* D] [Preadditive D] [Category* E] [Preadditive E]
    (R : Type*) [CommRing R] [Linear R D] [Linear R E]
    (F : D ⥤ E) [F.Additive] [F.Linear R]

lemma transportIntegral {X : E} {U : D} (e : X ≅ F.obj U) (g : End U) (h : IsIntegral R g)
    (f : End X) (hf : f ≫ e.hom = e.hom ≫ F.map g) : IsIntegral R f := by
  let φ : End U →ₐ[R] End X :=
    { toFun := fun a => e.hom ≫ F.map a ≫ e.inv
      map_one' := by change e.hom ≫ F.map (𝟙 U) ≫ e.inv = 𝟙 X; simp
      map_mul' := by
        intro a b
        simp [End.mul_def]
      map_zero' := by simp
      map_add' := by intro a b
                     rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
      commutes' := by
        intro r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change e.hom ≫ F.map (r • 𝟙 U) ≫ e.inv = r • 𝟙 X
        simp [Functor.map_smul, Linear.smul_comp, Linear.comp_smul] }
  have eq : f = φ g := by
    change f = e.hom ≫ F.map g ≫ e.inv
    rw [← Category.assoc, ← hf, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [eq]
  exact h.map φ
end

section
variable (p : C → Prop) (hp : ∀ Y : C, ∃ A : C, p A ∧ ∃ f : A ⟶ Y, Epi f)
    (hproj : ∀ A, p A → Projective A)
    (P : ObjectProperty (DerivedCategory.Bounded C)) [P.IsTriangulated]
    (hP : ∀ A, p A → ∀ i, P ((⟨(DerivedCategory.singleFunctor C i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C)))
    (hv : ∀ Z, P Z → ∃ a : ℤ, ∀ (U : DerivedCategory.Bounded C) (n : ℤ),
      n < a → U.obj.IsLE n → ∀ f : Z ⟶ U, f = 0)

include hp hproj hP hv in
lemma roof {D : Type*} [Category* D] (F : DerivedCategory.Bounded C ⥤ D)
    [F.IsLocalization P.trW] (X : DerivedCategory.Bounded C) (f : End (F.obj X)) :
    ∃ (U : DerivedCategory.Bounded C) (n : ℤ), U.obj.IsGE n ∧ U.obj.IsLE n ∧
      ∃ (e : F.obj X ≅ F.obj U) (g : End U), f ≫ e.hom = e.hom ≫ F.map g := by
  obtain ⟨r,hr⟩ := Localization.exists_leftFraction F P.trW f
  obtain ⟨Z,t,w,ht,hZ⟩ := (P.trW_iff' _).mp r.hs
  obtain ⟨a,ha⟩ := hv Z hZ
  obtain ⟨i,hi⟩ := X.property.1
  obtain ⟨j,hj⟩ := X.property.2
  let n := min i (a - 1)
  have hlo : X.obj.IsGE n := DerivedCategory.TStructure.t.isGE_of_ge X.obj n i (min_le_left _ _)
  have hhi : X.obj.IsLE (n + ((j - n).toNat : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le X.obj j _ (by omega)
  obtain ⟨U,h₁,h₂,v,hv',hU⟩ :=
    approximate p hp hproj P hP n (j-n).toNat X hlo hhi
  have hz : t ≫ v = 0 := ha U n (by dsimp [n]; omega) h₂ _
  obtain ⟨k,hk⟩ : ∃ k, v = r.s ≫ k := Triangle.yoneda_exact₂ _ ht v hz
  obtain ⟨g,hg⟩ := hU U h₂ (r.f ≫ k)
  refine ⟨U,n,h₁,h₂,Localization.isoOfHom F P.trW v hv',g,?_⟩
  have he : f ≫ F.map r.s = F.map r.f := by
    rw [hr]
    exact r.map_comp_map_s F _
  rw [Localization.isoOfHom_hom, ← F.map_comp, ← hg, hk, F.map_comp, ← Category.assoc, he,
    F.map_comp]
end

open OMA.S_singularity_category_strong_generation_conjecture
section
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w} (FGModuleCat.{u} R)]

lemma perfOne (A : FGModuleCat.{u} R) (ha : Module.Projective R A) (i : ℤ) :
    perf.{w} R ((⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} (FGModuleCat.{u} R))) := by
  let K := (CochainComplex.singleFunctor (FGModuleCat.{u} R) i).obj A
  refine ⟨K,⟨⟨i,i,fun j hj => ?_⟩,fun j => ?_⟩,⟨(singleFunctorIsoCompQ _ i).app A⟩⟩
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  by_cases hj : j = i
  · subst j
    change Module.Projective R
      (((HomologicalComplex.single (FGModuleCat.{u} R) (ComplexShape.up ℤ) i).obj A).X i)
    rw [HomologicalComplex.single_obj_X_self]
    exact ha
  have h : IsZero (K.X j) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hj
  have h' := ModuleCat.subsingleton_of_isZero
    ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map_isZero h)
  exact @Module.Projective.of_free _ _ _ _ _ (@Module.Free.of_subsingleton _ _ _ _ _ h')

lemma perfVanishing (Z : DerivedCategory.Bounded (FGModuleCat.{u} R)) (hz : perf.{w} R Z) :
    ∃ a : ℤ, ∀ (U : DerivedCategory.Bounded (FGModuleCat.{u} R)) (n : ℤ),
      n < a → U.obj.IsLE n → ∀ f : Z ⟶ U, f = 0 := by
  obtain ⟨K,⟨⟨a,b,hK⟩,hP⟩,⟨e⟩⟩ := hz
  refine ⟨a,fun U n hn hu f => ?_⟩
  apply ObjectProperty.hom_ext
  apply (cancel_epi e.inv).mp
  change e.inv ≫ f.hom = e.inv ≫ 0
  rw [comp_zero]
  exact vanishing K a b hK (fun i => fgProj R _ (hP i)) hn hu _

lemma integral (X : SingularityCategory.{w} R) (f : End X) : IsIntegral R f := by
  let F := (perf.{w} R).trW.Q
  let Y := F.objPreimage X
  let d : F.obj Y ≅ X := F.objObjPreimageIso X
  obtain ⟨U,n,h₁,h₂,e,g,hg⟩ := roof (fun A : FGModuleCat.{u} R => Module.Projective R A)
    (fgCover R) (fgProj R) (perf.{w} R) (perfOne R) (perfVanishing R) F Y
    (d.hom ≫ f ≫ d.inv)
  have := finiteU R U n h₁ h₂
  refine transportIntegral R F (d.symm ≪≫ e) g (Algebra.IsIntegral.isIntegral g) f ?_
  apply (cancel_epi d.hom).mp
  simpa using hg
end
end LiftEnd



open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
namespace Generation

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] {G X : C}

/-- Boundary case: the zero scalar kills every object, and the cone of zero
contains the target as a retract. -/
lemma splitOfZero {Y Z : C} (b : X ⟶ Y) (c : Y ⟶ Z⟦(1:ℤ)⟧)
    (h : Triangle.mk (0 : Z ⟶ X) b c ∈ distTriang C) : Nonempty (Retract X Y) := by
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ h (𝟙 X) (by change (0 : Z ⟶ X) ≫ 𝟙 X = 0; rw [zero_comp])
  exact ⟨⟨b,r,hr.symm⟩⟩

variable (z : 𝟭 C ⟶ 𝟭 C)
lemma annBase (hg : ∀ i : ℤ, z.app (G⟦i⟧) = 0)
    (hx : (ObjectProperty.singleton G).triangEnvelopeIter 0 X) :
    z.app X = 0 := by
  rw [ObjectProperty.triangEnvelopeIter_zero] at hx
  obtain ⟨W, hw, ⟨r⟩⟩ := hx
  have aux : z.app W = 0 := by
    clear r
    induction hw with
    | of_mem W hw =>
      obtain ⟨Y, i, e, hy⟩ := hw
      obtain rfl := (ObjectProperty.singleton_iff _ _).mp hy
      apply (cancel_mono e.hom).mp
      simpa [hg] using (z.naturality e.hom).symm
    | of_isoClosure e _ ih =>
      apply (cancel_mono e.inv).mp
      simpa [ih] using (z.naturality e.inv).symm
    | of_limitPresentation p _ ih =>
      apply p.isLimit.hom_ext
      intro j
      simpa [ih j] using (z.naturality (p.cone.π.app j)).symm
  simpa [aux] using congrArg (fun f => f ≫ r.r) (z.naturality r.i).symm

omit [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma movePow {Y : C} (f : X ⟶ Y) (k : ℕ) :
    ((id (α := End X) (z.app X)) ^ k) ≫ f = f ≫ (id (α := End Y) (z.app Y)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
      ← Category.assoc, show (id (α := End X) (z.app X)) ≫ f = f ≫ (id (α := End Y) (z.app Y)) from (z.naturality f).symm,
      Category.assoc]

lemma annIter (hg : ∀ i : ℤ, z.app (G⟦i⟧) = 0) {n : ℕ}
    (hx : (ObjectProperty.singleton G).triangEnvelopeIter n X) :
    (id (α := End X) (z.app X)) ^ (n+1) = 0 := by
  induction n generalizing X with
  | zero => rw [Nat.zero_add, pow_one]; exact annBase z hg hx
  | succ n ih =>
    rw [ObjectProperty.triangEnvelopeIter_succ] at hx
    obtain ⟨W, ⟨A, B, u, v, w, hT, ha, hb⟩, ⟨r⟩⟩ := hx
    rw [← ObjectProperty.triangEnvelopeIter_zero] at ha
    have hA : (id (α := End A) (z.app A)) = 0 := annBase z hg ha
    have hB := ih hb
    have hz : ((id (α := End W) (z.app W)) ^ (n+1)) ≫ v = 0 := by
      rw [movePow, hB, comp_zero]
    obtain ⟨g, he⟩ : ∃ g : W ⟶ A, (id (α := End W) (z.app W)) ^ (n+1) = g ≫ u :=
      Triangle.coyoneda_exact₂ _ hT _ hz
    have hW : (id (α := End W) (z.app W)) ^ (n+1+1) = 0 := by
      rw [pow_succ, End.mul_def, he, ← Category.assoc,
        show (id (α := End W) (z.app W)) ≫ g = g ≫ (id (α := End A) (z.app A)) from (z.naturality g).symm, hA, comp_zero, zero_comp]
    simpa only [hW,Category.assoc,r.retract,Category.comp_id,zero_comp,comp_zero] using congrArg (fun f => f ≫ r.r) (movePow z r.i (n+1+1))

/-- Mifune 2612.27638 Lemma 4.7, retract form, including exponent zero. -/
lemma koszulDescent {Y : C} (n : ℕ)
    (hr : ∀ g : End X, IsUnit (1 - (id (α := End X) (z.app X)) * g))
    {b : X ⟶ Y} {c : Y ⟶ X⟦(1:ℤ)⟧}
    (h : Triangle.mk ((id (α := End X) (z.app X)) ^ (n+1)) b c ∈ distTriang C)
    (hy : (id (α := End Y) (z.app Y)) ^ n = 0) :
    (id (α := End X) (z.app X)) ^ n = 0 ∧ Nonempty (Retract X Y) := by
  have hz : ((id (α := End X) (z.app X)) ^ n) ≫ b = 0 := by rw [movePow, hy, comp_zero]
  obtain ⟨g, he⟩ : ∃ g : End X, (id (α := End X) (z.app X)) ^ n = (id (α := End X) (z.app X)) ^ (n+1) * g :=
    Triangle.coyoneda_exact₂ _ h _ hz
  have hn : (id (α := End X) (z.app X)) ^ n = 0 := by
    apply (hr g).mul_right_cancel
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, zero_mul, sub_eq_zero]
    exact he
  rw [pow_succ, hn, zero_mul] at h
  exact ⟨hn, splitOfZero b c h⟩

variable [IsTriangulated C] (T : ObjectProperty C) [T.IsTriangulated] [T.IsStableUnderRetracts]

omit [T.IsStableUnderRetracts] in
lemma trPow {f : End X} (h : T.trW f) (n : ℕ) : T.trW (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact T.trW.id_mem _
  | succ n ih =>
    rw [pow_succ, End.mul_def]
    exact T.trW.comp_mem _ _ h ih

/-- If the cone is in the subcategory, so are all cones of powers.
Use one power higher than the uniform annihilator. -/
lemma detectMem (hg : ∀ i : ℤ, z.app (G⟦i⟧) = 0) {n : ℕ}
    (he : T ≤ (ObjectProperty.singleton G).triangEnvelopeIter n)
    (hr : ∀ g : End X, IsUnit (1 - (id (α := End X) (z.app X)) * g))
    (hc : T.trW ((id (α := End X) (z.app X)))) : T X := by
  obtain ⟨Y,b,c,h,hY⟩ := (T.trW_iff _).mp (trPow T hc (n+1+1))
  obtain ⟨_, ⟨r⟩⟩ := koszulDescent z (n+1) hr h (annIter z hg (he _ hY))
  exact T.prop_of_retract r hY

section Ring
variable {R A : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
lemma unitFinite {B : Type*} [CommRing B] [Algebra R B] [Module.Finite R B]
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (x : B) :
    IsUnit (1 - algebraMap R B r * x) := by
  by_contra hn
  obtain ⟨p,hp,hx⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  have hm : (p.comap (algebraMap R B)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal p
  have hpr : algebraMap R B r ∈ p := by
    change r ∈ p.comap (algebraMap R B)
    rwa [IsLocalRing.eq_maximalIdeal hm]
  have hone := p.add_mem hx (p.mul_mem_right x hpr)
  rw [sub_add_cancel] at hone
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

lemma unitIntegral {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (x : A)
    (hx : IsIntegral R x) : IsUnit (1 - algebraMap R A r * x) := by
  let S := Algebra.adjoin R ({x} : Set A)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    intro a ha b hb
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp hb
    rfl)
  have : Module.Finite R S := Algebra.finite_adjoin_simple_of_isIntegral hx
  let y : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  exact (unitFinite hr y).map S.val
end Ring

section
variable (R : Type*) [CommRing R] [Linear R C]
  [∀ n : ℤ, Functor.Linear R (shiftFunctor C n)]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [∀ n : ℤ, Functor.Linear R (shiftFunctor C n)] in
lemma act (a : R) (W : C) :
    (id (α := End W) (((Linear.toCatCenter R C a)).app W)) = algebraMap R (End W) a := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] in
lemma shiftAct (a : R) (W : C) (i : ℤ) :
    (shiftFunctor C i).map ((id (α := End W) (((Linear.toCatCenter R C a)).app W))) =
      (id (α := End (W⟦i⟧)) (((Linear.toCatCenter R C a)).app (W⟦i⟧))) := by
  change (shiftFunctor C i).map (a • 𝟙 W) = a • 𝟙 _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

end

end Generation
open OMA.S_singularity_category_strong_generation_conjecture

namespace Generation
section
variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [HasDerivedCategory.{w} (FGModuleCat.{u} R)]

omit [IsLocalRing R] in
lemma shiftLinear (n : ℤ) :
    Functor.Linear R (shiftFunctor (SingularityCategory.{w} R) n) := by
  have aux (m : ℤ) : Functor.Linear R
      (shiftFunctor (DerivedCategory.Bounded.{w} (FGModuleCat.{u} R)) m) := by
    let L := (DerivedCategory.TStructure.t (C := FGModuleCat.{u} R)).bounded.ι
    have : Functor.Linear R (shiftFunctor _ m ⋙ L) :=
      Functor.linear_of_iso R (L.commShiftIso m).symm
    constructor
    intro X Y f r
    apply L.map_injective
    rw [L.map_smul]
    exact (shiftFunctor _ m ⋙ L).map_smul r f
  exact Shift.linear_of_localization R (perf.{w} R).trW.Q (perf.{w} R).trW n

end
end Generation

namespace LiftEnd


variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory

lemma stalkExact {S : ShortComplex C} (hS : S.ShortExact) :
    ∃ c, Triangle.mk (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).map S.f) (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).map S.g) c ∈ distTriang (DerivedCategory.Bounded C) := by
  let i := (DerivedCategory.TStructure.t (C := C)).bounded.ι
  let δ : i.obj (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₃) ⟶ (i.obj (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₁))⟦(1:ℤ)⟧ := hS.singleδ
  let c : ((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₃ ⟶ (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₁)⟦(1:ℤ)⟧ := i.preimage
    (δ ≫ (i.commShiftIso (1:ℤ)).inv.app (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₁))
  refine ⟨c,(i.map_distinguished_iff _).mp ?_⟩
  rw [Functor.mapTriangle_obj]
  have hc : i.map c ≫ (i.commShiftIso (1:ℤ)).hom.app (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₁) = δ := by
    dsimp only [c]
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id δ
  change Triangle.mk (i.map (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).map S.f)) (i.map (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).map S.g))
    (i.map c ≫ (i.commShiftIso (1:ℤ)).hom.app (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj S.X₁)) ∈ distTriang _
  rw [hc]
  exact hS.singleTriangle_distinguished

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M N L : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    [AddCommGroup L] [Module R L] [Module.Finite R L]

lemma fgExact (f : M →ₗ[R] N) (g : N →ₗ[R] L) (hf : Function.Injective f)
    (hg : Function.Surjective g) (he : LinearMap.range f = LinearMap.ker g) :
    ∃ h : (ObjectProperty.homMk (ModuleCat.ofHom f) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N)) ≫ (ObjectProperty.homMk (ModuleCat.ofHom g) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R L)) = 0, (ShortComplex.mk ((ObjectProperty.homMk (ModuleCat.ofHom f) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N))) ((ObjectProperty.homMk (ModuleCat.ofHom g) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R L))) h).ShortExact := by
  let i := forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)
  have hz : (ObjectProperty.homMk (ModuleCat.ofHom f) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N)) ≫ (ObjectProperty.homMk (ModuleCat.ofHom g) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R L)) = 0 := by
    ext x
    change g (f x) = 0
    exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f x)
  refine ⟨hz,?_⟩
  let S := ShortComplex.mk ((ObjectProperty.homMk (ModuleCat.ofHom f) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N))) ((ObjectProperty.homMk (ModuleCat.ofHom g) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R L))) hz
  have hm : Mono S.f := i.mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hf)
  have hp : Epi S.g := i.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr hg)
  exact ShortComplex.ShortExact.mk ((S.exact_map_iff_of_faithful i).mp
    ((S.map i).moduleCat_exact_iff_range_eq_ker.mpr he))

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : FGModuleCat.{u} R ⥤ D) [F.Additive]
    (T : ObjectProperty D) [T.IsTriangulated] [T.IsStableUnderRetracts]
    (hF : ∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact →
      ∃ c, Triangle.mk (F.map S.f) (F.map S.g) c ∈ distTriang D)

omit [F.Additive] in
include hF in
lemma seqExt (f : M →ₗ[R] N) (g : N →ₗ[R] L) (hf : Function.Injective f)
    (hg : Function.Surjective g) (he : LinearMap.range f = LinearMap.ker g) :
    (T (F.obj (FGModuleCat.of R M)) → T (F.obj (FGModuleCat.of R L)) → T (F.obj (FGModuleCat.of R N))) ∧
      (T (F.obj (FGModuleCat.of R L)) → T.trW (F.map ((ObjectProperty.homMk (ModuleCat.ofHom f) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N))))) ∧
      (T (F.obj (FGModuleCat.of R M)) → T.trW (F.map ((ObjectProperty.homMk (ModuleCat.ofHom g) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R L))))) := by
  obtain ⟨hz,h⟩ := fgExact f g hf hg he
  obtain ⟨c,hc⟩ := hF _ h
  exact ⟨T.ext_of_isTriangulatedClosed₂ _ hc,
    (T.trW_iff_of_distinguished _ hc).mpr,(T.trW_iff_of_distinguished' _ hc).mpr⟩

omit [IsNoetherianRing R] in
lemma inZero (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Subsingleton M] : T (F.obj (FGModuleCat.of R M)) := by
  apply T.prop_of_isZero
  apply F.map_isZero
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  ext x
  exact Subsingleton.elim _ _

omit [IsNoetherianRing R] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [F.Additive] [T.IsTriangulated] in
lemma inEquiv (e : M ≃ₗ[R] N) (h : T (F.obj (FGModuleCat.of R M))) : T (F.obj (FGModuleCat.of R N)) := by
  let i : FGModuleCat.of R M ≅ FGModuleCat.of R N :=
    ⟨(ObjectProperty.homMk (ModuleCat.ofHom e.toLinearMap) : (FGModuleCat.of R M) ⟶ (FGModuleCat.of R N)), (ObjectProperty.homMk (ModuleCat.ofHom e.symm.toLinearMap) : (FGModuleCat.of R N) ⟶ (FGModuleCat.of R M)), by ext x; exact e.symm_apply_apply x,
      by ext x; exact e.apply_symm_apply x⟩
  exact T.prop_of_iso (F.mapIso i) h

include hF in
lemma badCyclic (h : ¬ T (F.obj (FGModuleCat.of R M))) :
    ∃ I : Ideal R, Module.annihilator R M ≤ I ∧ ¬ T (F.obj (FGModuleCat.of R (R ⧸ I))) := by
  classical
  let bad : Set (Submodule R M) := {K |
    ∃ (A : FGModuleCat.{u} R) (f : M →ₗ[R] A), Function.Surjective f ∧
      K = f.ker ∧ ¬ T (F.obj (FGModuleCat.of R A))}
  have hw : WellFounded ((· > ·) : Submodule R M → Submodule R M → Prop) :=
    IsNoetherian.wf inferInstance
  obtain ⟨K,⟨A,f,hf,rfl,hA⟩,hmax⟩ := hw.has_min bad
    ⟨_,FGModuleCat.of R M, LinearMap.id,Function.surjective_id,rfl,h⟩
  have hn : Nontrivial A := by
    by_contra! hs
    exact hA (inZero F T A)
  obtain ⟨x,hx⟩ := exists_ne (0:A)
  let t := LinearMap.toSpanSingleton R A x
  let B := LinearMap.range t
  have hB : T (F.obj (FGModuleCat.of R (A ⧸ B))) := by
    by_contra hbad
    have hk := hmax _ ⟨FGModuleCat.of R (A ⧸ B), B.mkQ.comp f, B.mkQ_surjective.comp hf,
      rfl,hbad⟩
    apply hk
    refine lt_of_le_of_ne (fun y hy => ?_) ?_
    · change B.mkQ (f y) = 0
      rw [LinearMap.mem_ker.mp hy, map_zero]
    · intro he
      obtain ⟨y,hy⟩ := hf x
      have hm : y ∈ (B.mkQ.comp f).ker := by
        change B.mkQ (f y) = 0
        rw [hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨1,by simp [t]⟩
      rw [← he] at hm
      exact hx (hy.symm.trans (LinearMap.mem_ker.mp hm))
  refine ⟨t.ker,?_,fun ht => hA ((seqExt F T hF B.subtype B.mkQ B.subtype_injective
    B.mkQ_surjective (by rw [Submodule.range_subtype, Submodule.ker_mkQ])).1
      (inEquiv F T t.quotKerEquivRange ht) hB)⟩
  intro r hr
  obtain ⟨y,hy⟩ := hf x
  change r • x = 0
  rw [← hy, ← map_smul, Module.mem_annihilator.mp hr y, map_zero]

omit [IsNoetherianRing R] in
lemma annQuot (I : Ideal R) : Module.annihilator R (R ⧸ I) = I := by
  ext a
  rw [Module.mem_annihilator]
  constructor
  · intro h
    have e := h (1 : R ⧸ I)
    rw [Algebra.smul_def, mul_one] at e
    exact (Ideal.Quotient.eq_zero_iff_mem).mp e
  · intro h x
    rw [Algebra.smul_def]
    have e : algebraMap R (R ⧸ I) a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h
    rw [e, zero_mul]

include hF in
lemma badPrime (h : ¬ T (F.obj (FGModuleCat.of R M))) :
    ∃ I : Ideal R, I.IsPrime ∧ ¬ T (F.obj (FGModuleCat.of R (R ⧸ I))) ∧
      ∀ s : R, s ∉ I → T.trW (F.map ((ObjectProperty.homMk (ModuleCat.ofHom (s • (LinearMap.id : (R ⧸ I) →ₗ[R] (R ⧸ I)))) : (FGModuleCat.of R (R ⧸ I)) ⟶ (FGModuleCat.of R (R ⧸ I))))) := by
  obtain ⟨J,_,hj⟩ := badCyclic F T hF h
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := IsNoetherian.wf inferInstance
  obtain ⟨I,hi,hmax⟩ := hw.has_min {I : Ideal R | ¬ T (F.obj (FGModuleCat.of R (R ⧸ I)))} ⟨J,hj⟩
  change ¬ T (F.obj (FGModuleCat.of R (R ⧸ I))) at hi
  have good (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A]
      (hle : I ≤ Module.annihilator R A) (s : R) (hs : s ∉ I)
      (ha : ∀ x : A, s • x = 0) : T (F.obj (FGModuleCat.of R A)) := by
    by_contra hn
    obtain ⟨K,hK,hbad⟩ := badCyclic F T hF hn
    exact hmax K hbad (lt_of_le_of_ne (hle.trans hK)
      (fun e => hs (e.ge (hK (Module.mem_annihilator.mpr ha)))))
  let m := fun s : R => s • (LinearMap.id : (R ⧸ I) →ₗ[R] (R ⧸ I))
  have kill (r : R) (hr : r ∈ I) (x : R ⧸ I) : r • x = 0 :=
    Module.mem_annihilator.mp (show r ∈ Module.annihilator R (R ⧸ I) by rwa [annQuot]) x
  have cok (s : R) (hs : s ∉ I) : T (F.obj (FGModuleCat.of R ((R ⧸ I) ⧸ (m s).range))) := by
    apply good _ _ s hs
    · intro y
      obtain ⟨x,rfl⟩ := (m s).range.mkQ_surjective y
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x,rfl⟩
    · intro r hr
      apply Module.mem_annihilator.mpr
      intro y
      obtain ⟨x,rfl⟩ := (m s).range.mkQ_surjective y
      rw [← map_smul, kill r hr, map_zero]
  have prime : I.IsPrime := by
    constructor
    · intro he
      have hsub : Subsingleton (R ⧸ I) :=
        ⟨fun x y => by
          have h1 : (1 : R) ∈ I := (Ideal.eq_top_iff_one I).mp he
          simpa using (kill 1 h1 x).trans (kill 1 h1 y).symm⟩
      exact hi (inZero F T _)
    · intro r s hrs
      by_contra! hb
      let B := (m s).range
      have he := (seqExt F T hF B.subtype B.mkQ B.subtype_injective B.mkQ_surjective
        (by rw [Submodule.range_subtype, Submodule.ker_mkQ])).1
      apply hi
      refine he (good _ ?_ r hb.1 ?_) (cok s hb.2)
      · intro a ha
        exact Module.mem_annihilator.mpr (fun x => Subtype.ext (kill a ha x.val))
      · intro x
        obtain ⟨u,hu⟩ := x.property
        apply Subtype.ext
        change r • x.val = 0
        rw [← hu]
        change r • s • u = 0
        rw [← mul_smul,kill _ hrs]
  refine ⟨I,prime,hi,fun s hs => ?_⟩
  have inj : Function.Injective (m s) := by
    intro x y hxy
    change s • x = s • y at hxy
    rw [Algebra.smul_def, Algebra.smul_def,Ideal.Quotient.algebraMap_eq] at hxy
    exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hs) hxy
  exact (seqExt F T hF (m s) (m s).range.mkQ inj (m s).range.mkQ_surjective
    (Submodule.ker_mkQ _).symm).2.1 (cok s hs)
end

section
variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    (p : C → Prop) (hp : ∀ Y : C, ∃ A : C, p A ∧ ∃ f : A ⟶ Y, Epi f)
    (hproj : ∀ A, p A → Projective A)
    (P : ObjectProperty (DerivedCategory.Bounded C)) [P.IsTriangulated]
    (hP : ∀ A, p A → ∀ i, P ((⟨(DerivedCategory.singleFunctor C i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C)))
    (F : DerivedCategory.Bounded C ⥤ D) [F.IsLocalization P.trW] [F.EssSurj] [F.CommShift ℤ]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] in
include hp hproj hP in
lemma rep (W : D) :
    ∃ (A : C) (n : ℤ), Nonempty (W ≅ (F.obj (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj A))⟦n⟧) := by
  let X := F.objPreimage W
  let d : F.obj X ≅ W := F.objObjPreimageIso W
  obtain ⟨i,hi⟩ := X.property.1
  obtain ⟨j,hj⟩ := X.property.2
  have hhi : X.obj.IsLE (i + ((j - i).toNat : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le X.obj j _ (by omega)
  obtain ⟨U,h₁,h₂,v,hv,_⟩ := approximate p hp hproj P hP i (j-i).toNat X hi hhi
  obtain ⟨A,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE U.obj i
  let L := (DerivedCategory.TStructure.t (C := C)).bounded.ι
  let e' : U ≅ (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj A)⟦-i⟧ := ObjectProperty.isoMk _
    (e ≪≫ ((singleFunctors C).shiftIso (-i) i 0 (by simp)).symm.app A ≪≫
      ((L.commShiftIso (-i)).app (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj A)).symm)
  exact ⟨A,-i,⟨d.symm ≪≫ Localization.isoOfHom F P.trW v hv ≪≫ F.mapIso e' ≪≫
    (F.commShiftIso (-i)).app (((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).obj A)⟩⟩
end

lemma stalkAdd : ((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).Additive := by
  constructor
  intro X Y f g
  apply ObjectProperty.hom_ext
  change (singleFunctor C 0).map (f+g) = (singleFunctor C 0).map f + (singleFunctor C 0).map g
  rw [Functor.map_add]

lemma stalkLinear (R : Type*) [CommRing R] [Linear R C] :
    Functor.Linear R ((DerivedCategory.TStructure.t (C := C)).bounded.lift (DerivedCategory.singleFunctor C 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) := by
  constructor
  intro X Y f r
  apply ObjectProperty.hom_ext
  exact (singleFunctor C 0).map_smul r f

open OMA.S_singularity_category_strong_generation_conjecture
section
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
lemma outsidePrime (T : ObjectProperty (SingularityCategory.{w} R))
    [T.IsTriangulated] [T.IsStableUnderRetracts] (ht : T ≠ ⊤) :
    ∃ I : Ideal R, I.IsPrime ∧ ¬ T ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I))) ∧
      ∀ s : R, s ∉ I → T.trW (s • 𝟙 ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I)))) := by
  have h : ∃ X, ¬ T X := by
    by_contra! h
    exact ht (top_unique (fun X _ => h X))
  obtain ⟨X,hX⟩ := h
  let Q' := (perf.{w} R).trW.Q
  obtain ⟨A,n,⟨e⟩⟩ := rep (fun A : FGModuleCat.{u} R => Module.Projective R A)
    (fgCover R) (fgProj R) (perf.{w} R) (perfOne R) Q' X
  have hA : ¬ T ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj A) := fun ha =>
    hX (T.prop_of_iso e.symm ((T.prop_shift_iff_of_isStableUnderShift _ _).mpr ha))
  have : ((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)).Additive := stalkAdd
  have : Functor.Linear R ((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) := stalkLinear R
  have hF (S : ShortComplex (FGModuleCat.{u} R)) (hS : S.ShortExact) :
      ∃ c, Triangle.mk ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).map S.f) ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).map S.g) c ∈ distTriang _ := by
    obtain ⟨c,hc⟩ := stalkExact hS
    have h' := Q'.map_distinguished _ hc
    rw [Functor.mapTriangle_obj] at h'
    exact ⟨_,h'⟩
  obtain ⟨I,hI,hi,hs⟩ := badPrime (((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q) T hF hA
  refine ⟨I,hI,hi,fun s hsi => ?_⟩
  have hs' := hs s hsi
  let M := FGModuleCat.of R (R ⧸ I)
  have he : (ObjectProperty.homMk (ModuleCat.ofHom (s • (LinearMap.id : (R ⧸ I) →ₗ[R] (R ⧸ I)))) : (FGModuleCat.of R (R ⧸ I)) ⟶ (FGModuleCat.of R (R ⧸ I))) = s • 𝟙 M := by
    rfl
  rw [he,Functor.map_smul,CategoryTheory.Functor.map_id] at hs'
  exact hs'
end
end LiftEnd

namespace Generation
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (T : ObjectProperty C) [T.IsTriangulated] [T.IsStableUnderRetracts]

lemma mem_of_factor {X Z : C} (hz : T Z) (a : X ⟶ Z) (b : Z ⟶ X) (h : T.trW (a ≫ b)) :
    T X := by
  obtain ⟨U,u,w,ht⟩ := distinguished_cocone_triangle₁ a
  have hu : T.trW u := (T.trW_iff_of_distinguished _ ht).mpr hz
  have he : u ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ ht
  have h0 := T.trW.comp_mem u _ hu h
  rw [← Category.assoc, he, zero_comp] at h0
  obtain ⟨Y,c,d,hY,hy⟩ := (T.trW_iff _).mp h0
  exact T.prop_of_retract (splitOfZero c d hY).some hy
end Generation

open LiftEnd
namespace Generation
section
variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
  (T : ObjectProperty (SingularityCategory.{w} R)) [T.IsTriangulated] [T.IsStableUnderRetracts]

lemma primeObstruction {G : SingularityCategory.{w} R} {n : ℕ}
    (hnz : ∃ X, T X ∧ ¬ IsZero X)
    (he : T ≤ (ObjectProperty.singleton G).triangEnvelopeIter n) (ht : T ≠ ⊤) :
    ∃ I : Ideal R, I.IsPrime ∧ (RingHom.ker (algebraMap R (End G))) ≤ I ∧ ¬ T ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I))) ∧
      ∀ s : R, s ∉ I → ∀ Z, T Z → ∀ (a : (((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I)) ⟶ Z) (b : Z ⟶ (((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I))),
        s • 𝟙 ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj (FGModuleCat.of R (R ⧸ I))) ≠ a ≫ b := by
  have hlin := shiftLinear.{w} R
  obtain ⟨I,hI,hi,hs⟩ := outsidePrime R T ht
  refine ⟨I,hI,?_,hi,?_⟩
  · intro s hsG
    by_contra hsI
    have hg (i : ℤ) : (Linear.toCatCenter R _ s).app (G⟦i⟧) = 0 := by
      change (id (α := End (G⟦i⟧)) (((Linear.toCatCenter R _ s)).app (G⟦i⟧))) = 0
      rw [← shiftAct,act,RingHom.mem_ker.mp hsG,Functor.map_zero]
    have hmax : s ∈ IsLocalRing.maximalIdeal R := by
      obtain ⟨Y,hY,hY'⟩ := hnz
      have hk := annIter _ hg (he _ hY)
      rw [act] at hk
      rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
      intro hu
      have he' : (1:End Y) = 0 := by
        apply ((hu.map (algebraMap R (End Y))).pow (n+1)).mul_right_cancel
        rw [hk,mul_zero,mul_zero]
      exact hY' ((IsZero.iff_id_eq_zero _).mpr he')
    apply hi
    apply detectMem _ T hg he _ (hs s hsI)
    intro g
    rw [act]
    exact unitIntegral hmax g (LiftEnd.integral R _ g)
  · intro s hsi Z hZ a b hab
    exact hi (mem_of_factor T hZ a b (hab ▸ hs s hsi))
end
end Generation

namespace Generation

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] {X : C} {G : ObjectProperty C}


variable [IsTriangulated C]

/-- Adaptive tests for membership and factorization through a generation layer. -/
lemma testing (G : ObjectProperty C) :
    ∃ t : ℕ → MorphismProperty C,
      (∀ {X Y : C} (p : X ⟶ Y), t 0 p → p = 0) ∧
      (∀ {n : ℕ} {X Y : C} (p : X ⟶ Y), t (n+1) p →
        ∃ A, ObjectProperty.triangEnvelopeIter G 0 A ∧ ∃ q : X ⟶ A, ∀ (Z : C) (u : Z ⟶ X), u ≫ q = 0 → t n (u ≫ p)) ∧
      (∀ {X Y : C} {n : ℕ}, ObjectProperty.triangEnvelopeIter G n X → ∀ p : Y ⟶ X, t (n+1) p) ∧
      (∀ {X : C} {n : ℕ}, t (n+1) (𝟙 X) → ObjectProperty.triangEnvelopeIter G n X) ∧
      (∀ {X Y : C} (p : X ⟶ Y), (∃ A, ObjectProperty.triangEnvelopeIter G 0 A ∧ ∃ (a : X ⟶ A) (b : A ⟶ Y), p = a ≫ b) → t 1 p) ∧
      (∀ {X Y Z : C} {n m : ℕ} (a : X ⟶ Y) (b : X ⟶ Z), t n a →
        (∀ (V : C) (u : V ⟶ X), u ≫ a = 0 → t m (u ≫ b)) → t (m+n) b) := by
  let tests : ℕ → MorphismProperty C :=
    Nat.rec (motive := fun _ => MorphismProperty C)
      (fun _ _ p => p = 0) (fun _ t X _ p => ∃ A, ObjectProperty.triangEnvelopeIter G 0 A ∧ ∃ q : X ⟶ A,
        ∀ (Y : C) (u : Y ⟶ X), u ≫ q = 0 → t (u ≫ p))
  have tests_post {X : C} {n : ℕ} {Y Z : C} {p : X ⟶ Y} (h : tests n p)
      (v : Y ⟶ Z) : tests n (p ≫ v) := by
    induction n generalizing X with
    | zero =>
      change p = 0 at h
      change p ≫ v = 0
      rw [h,zero_comp]
    | succ n ih =>
      obtain ⟨A,ha,q,hq⟩ := h
      refine ⟨A,ha,q,fun W u hu => ?_⟩
      rw [← Category.assoc]
      exact ih (hq W u hu)

  have oneTest {X : C} {Y : C} (h : ObjectProperty.triangEnvelopeIter G 0 X) (p : Y ⟶ X) : tests 1 p :=
    ⟨X,h,p,fun _ _ hu => hu⟩

  have tests_of_layer {X : C} {n : ℕ} {Y : C} (h : ObjectProperty.triangEnvelopeIter G n X) (p : Y ⟶ X) :
      tests (n+1) p := by
    induction n generalizing X Y with
    | zero => exact oneTest h p
    | succ n ih =>

      rw [ObjectProperty.triangEnvelopeIter_succ'] at h
      obtain ⟨W,⟨A,B,a,b,c,ht,ha,hb⟩,⟨r⟩⟩ := h
      rw [← ObjectProperty.triangEnvelopeIter_zero] at hb
      refine ⟨B,hb,p ≫ r.i ≫ b,?_⟩
      intro U u hu
      obtain ⟨k,hk⟩ : ∃ k : U ⟶ A, u ≫ p ≫ r.i = k ≫ a :=
        Triangle.coyoneda_exact₂ _ ht _ (by change (_ ≫ _ ≫ _) ≫ b = 0; simpa using hu)
      have he : u ≫ p = k ≫ a ≫ r.r := by
        simpa using congrArg (fun f => f ≫ r.r) hk
      rw [he]
      exact tests_post (n := n+1) (p := k) (ih ha k) _

  have coneOfTests {X : C} {n : ℕ} {Y : C} {p : X ⟶ Y} (h : tests (n+1) p) :
      ∃ (U : C) (f : U ⟶ X), (ObjectProperty.triangEnvelopeIter G n).trW f ∧ f ≫ p = 0 := by
    induction n generalizing X with
    | zero =>
      obtain ⟨A,ha,q,hq⟩ := h
      obtain ⟨U,u,w,ht⟩ := distinguished_cocone_triangle₁ q
      exact ⟨U,u,((ObjectProperty.triangEnvelopeIter G 0).trW_iff _).mpr ⟨A,q,w,ht,ha⟩,
        hq U u (comp_distTriang_mor_zero₁₂ _ ht)⟩
    | succ n ih =>
      obtain ⟨A,ha,q,hq⟩ := h
      obtain ⟨U,u,w,ht⟩ := distinguished_cocone_triangle₁ q
      obtain ⟨V,v,hv,hz⟩ := ih (hq U u (comp_distTriang_mor_zero₁₂ _ ht))
      obtain ⟨B,b,c,ht',hb⟩ := ((ObjectProperty.triangEnvelopeIter G n).trW_iff _).mp hv
      obtain ⟨W,g,k,hW⟩ := distinguished_cocone_triangle (v ≫ u)
      let oct := Triangulated.someOctahedron rfl ht' ht hW
      refine ⟨V,v ≫ u,((ObjectProperty.triangEnvelopeIter G (n+1)).trW_iff _).mpr ⟨W,g,k,hW,?_⟩, by
        rw [Category.assoc, hz]⟩

      rw [ObjectProperty.triangEnvelopeIter_succ', ← ObjectProperty.triangEnvelopeIter_zero]
      exact ObjectProperty.le_retractClosure _ W ⟨B,A,_,_,_,oct.mem,hb,ha⟩

  have tests_iff {X : C} {n : ℕ} : tests (n+1) (𝟙 X) ↔ ObjectProperty.triangEnvelopeIter G n X := by
    refine ⟨fun h => ?_,fun h => tests_of_layer h _⟩
    obtain ⟨U,f,hf,hz⟩ := coneOfTests h
    rw [Category.comp_id] at hz
    subst f
    obtain ⟨W,b,c,hT,hW⟩ := ((ObjectProperty.triangEnvelopeIter G n).trW_iff _).mp hf
    exact (ObjectProperty.triangEnvelopeIter G n).prop_of_retract (splitOfZero b c hT).some hW

  have factorTests {X : C} {n : ℕ} {Y : C} {p : X ⟶ Y} :
      tests (n+1) p ↔ ∃ A, ObjectProperty.triangEnvelopeIter G n A ∧ ∃ (a : X ⟶ A) (b : A ⟶ Y), p = a ≫ b := by
    constructor
    · intro h
      obtain ⟨U,f,hf,hz⟩ := coneOfTests h
      obtain ⟨A,a,c,hT,hA⟩ := ((ObjectProperty.triangEnvelopeIter G n).trW_iff _).mp hf
      obtain ⟨b,hb⟩ := Triangle.yoneda_exact₂ _ hT p hz
      exact ⟨A,hA,a,b,hb⟩
    · rintro ⟨A,hA,a,b,rfl⟩
      exact tests_post (n := n+1) (p := a) (tests_of_layer hA a) b

  have testConcat {X : C} {Y Z : C} {n m : ℕ} (a : X ⟶ Y) (b : X ⟶ Z)
      (h : tests n a)
      (hc : ∀ (V : C) (u : V ⟶ X), u ≫ a = 0 → tests m (u ≫ b)) :
      tests (m+n) b := by
    induction n generalizing X with
    | zero =>
      change a = 0 at h
      subst a
      simpa using hc X (𝟙 X) (by simp)
    | succ n ih =>
      obtain ⟨A,hA,q,hq⟩ := h
      rw [← Nat.add_assoc]
      refine ⟨A,hA,q,fun V u hu => ih (u ≫ a) (u ≫ b) (hq _ u hu) ?_⟩
      intro W v hv
      simpa only [Category.assoc] using hc W (v ≫ u) (by rw [Category.assoc,hv])
  exact ⟨tests,fun _ h => h,fun _ h => h,fun h p => tests_of_layer h p,
    fun h => tests_iff.mp h,fun p h => (factorTests (n := 0) (p := p)).mpr h,
    fun a b h h' => testConcat a b h h'⟩
variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (P : ObjectProperty C) [P.IsTriangulated] (F : C ⥤ D)
    [F.IsLocalization P.trW] [F.Additive] [F.CommShift ℤ]

omit [IsTriangulated C] [IsTriangulated D] in
lemma liftBase {A : D} {M : C} (hm : G M)
    (ha : ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton (F.obj M)) 0 A) :
    ∃ B : C, ObjectProperty.triangEnvelopeIter G 0 B ∧ Nonempty (Retract A (F.obj B)) := by

  rw [ObjectProperty.triangEnvelopeIter_zero] at ha
  obtain ⟨W,hw,⟨r⟩⟩ := ha
  let B := (G.shiftClosure ℤ).binaryProductsClosure
  suffices h : ∃ Y, B Y ∧ Nonempty (F.obj Y ≅ W) by
    obtain ⟨Y,hY,⟨e⟩⟩ := h
    refine ⟨Y,?_,⟨r.trans (Retract.ofIso e.symm)⟩⟩

    rw [ObjectProperty.triangEnvelopeIter_zero]
    exact B.le_retractClosure _ hY
  clear r
  induction hw with
  | of_mem W hw =>
    obtain ⟨Z,i,e,hz⟩ := hw
    obtain rfl := (ObjectProperty.singleton_iff _ _).mp hz
    refine ⟨M⟦i⟧,?_,⟨(F.commShiftIso i).app M ≪≫ e.symm⟩⟩
    exact .of_mem _ ⟨M,i,Iso.refl _,hm⟩
  | of_isoClosure e _ ih =>
    obtain ⟨Y,hY,⟨d⟩⟩ := ih
    exact ⟨Y,hY,⟨d ≪≫ e⟩⟩
  | of_limitPresentation p _ ih =>
    choose Y hY hE using ih
    let L := Discrete.functor (fun i : WalkingPair => Y ⟨i⟩)
    let e : L ⋙ F ≅ p.diag := Discrete.natIso (fun i => (hE i).some)
    let s := F.mapCone (limit.cone L)
    have hs : IsLimit s := isLimitOfPreserves F (limit.isLimit L)
    have hs' := (IsLimit.postcomposeHomEquiv e s).symm hs
    exact ⟨limit L,B.prop_limit L (fun i => hY i),⟨hs'.conePointUniqueUpToIso p.isLimit⟩⟩

/-- Lifting a ObjectProperty.triangEnvelopeIter bound through a Verdier quotient, with the entire kernel
allowed as building blocks in the source. -/
lemma liftLayers {M : C} {n : ℕ}
    (h : ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton (F.obj M)) n (F.obj X)) :
    ObjectProperty.triangEnvelopeIter (P ⊔ ObjectProperty.singleton M) (2*n+2) X := by
  have hm : (P ⊔ ObjectProperty.singleton M) M :=
    ObjectProperty.singleton_le_iff.mp le_sup_right
  let G := P ⊔ ObjectProperty.singleton M
  obtain ⟨t,_,_,tests_of_layer,hi,factorTests,testConcat⟩ := testing G
  obtain ⟨t',tz,ts,th,_⟩ := testing (ObjectProperty.singleton (F.obj M))
  have hP : P ≤ G := le_sup_left
  have liftTests {X : C} {Y : C} {n : ℕ} {p : X ⟶ Y}
      (ht : t' n (F.map p)) :
      t (2*n+1) p := by
    induction n generalizing X with
    | zero =>
      replace ht := tz _ ht
      rw [← F.map_zero, MorphismProperty.map_eq_iff_postcomp F P.trW] at ht
      obtain ⟨Z,s,hs,hps⟩ := ht
      rw [zero_comp] at hps
      obtain ⟨W,g,k,hg,hw⟩ := (P.trW_iff' _).mp hs
      obtain ⟨a,ha⟩ : ∃ a : X ⟶ W, p = a ≫ g := Triangle.coyoneda_exact₂ _ hg p hps
      exact factorTests _ ⟨W,G.le_triangEnvelopeIter 0 _ (hP _ hw),a,g,ha⟩
    | succ n ih =>
      obtain ⟨A,hA,q,hq⟩ := ts _ ht
      obtain ⟨B,hB,⟨r⟩⟩ := liftBase F hm hA
      obtain ⟨t,he⟩ := Localization.exists_leftFraction F P.trW (q ≫ r.i)
      obtain ⟨Z,b,c,hT,hZ⟩ := (P.trW_iff _).mp t.hs
      have hY : ObjectProperty.triangEnvelopeIter G 1 t.Y' := by

        rw [ObjectProperty.triangEnvelopeIter_succ, ← ObjectProperty.triangEnvelopeIter_zero]
        exact ObjectProperty.le_retractClosure _ _ ⟨B,Z,t.s,b,c,hT,hB,G.le_triangEnvelopeIter 0 _ (hP _ hZ)⟩
      rw [show 2*(n+1)+1 = (2*n+1)+(1+1) by omega]
      apply testConcat t.f p (tests_of_layer hY _)
      intro V u hu
      apply ih
      rw [F.map_comp]
      apply hq
      have hz : F.map u ≫ q ≫ r.i = 0 := by
        have := Localization.inverts F P.trW t.s t.hs
        apply (cancel_mono (F.map t.s)).mp
        rw [he,Category.assoc,MorphismProperty.LeftFraction.map_comp_map_s,← F.map_comp,hu,
          F.map_zero,zero_comp]
      simpa using congrArg (fun f => f ≫ r.r) hz
  have htest := th h (F.map (𝟙 X))
  have hh := liftTests (p := 𝟙 X) htest
  rw [show 2*(n+1)+1 = (2*n+2)+1 by omega] at hh
  exact hi hh

omit [IsTriangulated C] in
lemma singletonCongr {Y : C} (e : X ≅ Y) (n : ℕ) :
    ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton X) n = ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton Y) n := by
  have hs {A B : C} (f : A ≅ B) :
      (ObjectProperty.singleton A).shiftClosure ℤ ≤ (ObjectProperty.singleton B).shiftClosure ℤ := by
    rw [ObjectProperty.shiftClosure_le_iff, ObjectProperty.singleton_le_iff]
    exact ((ObjectProperty.singleton B).shiftClosure ℤ).prop_of_iso f.symm
      ((ObjectProperty.singleton B).le_shiftClosure B (by simp))
  unfold ObjectProperty.triangEnvelopeIter
  rw [le_antisymm (hs e) (hs e.symm)]

variable [F.IsTriangulated] (T : ObjectProperty D) [T.IsTriangulated] [T.IsStableUnderRetracts]

lemma vanish [P.IsClosedUnderIsomorphisms] (h : P X) : IsZero (F.obj X) := by
  obtain ⟨Y,b,c,ht⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  have hw : P.trW (0 : X ⟶ X) := (P.trW_iff _).mpr
    ⟨Y,b,c,ht,P.ext_of_isTriangulatedClosed₃ _ ht h h⟩
  have he := Localization.inverts F P.trW (0 : X ⟶ X) hw
  rw [Functor.map_zero] at he
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (0 : F.obj X ⟶ F.obj X)).mp
  rw [comp_zero,zero_comp]

omit [IsTriangulated C] in
lemma singletonShift (i : ℤ) (M : C) (n : ℕ) :
    ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton (M⟦i⟧)) n = ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton M) n := by
  have hs : (ObjectProperty.singleton (M⟦i⟧)).shiftClosure ℤ = (ObjectProperty.singleton M).shiftClosure ℤ := by
    apply le_antisymm
    · rw [ObjectProperty.shiftClosure_le_iff, ObjectProperty.singleton_le_iff]
      exact (((ObjectProperty.singleton M).shiftClosure ℤ).prop_shift_iff_of_isStableUnderShift M i).mpr
        ((ObjectProperty.singleton M).le_shiftClosure M (by simp))
    · rw [ObjectProperty.shiftClosure_le_iff, ObjectProperty.singleton_le_iff]
      exact (((ObjectProperty.singleton (M⟦i⟧)).shiftClosure ℤ).prop_shift_iff_of_isStableUnderShift M i).mp
        ((ObjectProperty.singleton (M⟦i⟧)).le_shiftClosure _ (by simp))
  unfold ObjectProperty.triangEnvelopeIter
  rw [hs]

end Generation

namespace Generation
open LiftEnd OMA.S_singularity_category_strong_generation_conjecture
variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    (T : ObjectProperty (SingularityCategory.{w} R)) [T.IsTriangulated] [T.IsStableUnderRetracts]

lemma moduleGenerator
    (hgen : ∃ G, T G ∧ ∃ k : ℕ, T = (ObjectProperty.singleton G).triangEnvelopeIter k) :
    ∃ (A : FGModuleCat.{u} R) (k : ℕ), T ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj A) ∧
      T ≤ (ObjectProperty.singleton ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj A)).triangEnvelopeIter k := by
  obtain ⟨G,hG,k,hk⟩ := hgen
  obtain ⟨A,i,⟨e⟩⟩ := rep (fun A : FGModuleCat.{u} R => Module.Projective R A)
    (fgCover R) (fgProj R) (perf.{w} R) (perfOne R) (perf.{w} R).trW.Q G
  refine ⟨A,k,(T.prop_shift_iff_of_isStableUnderShift _ i).mp (T.prop_of_iso e hG),?_⟩
  change T ≤ ObjectProperty.triangEnvelopeIter (ObjectProperty.singleton ((((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩)) ⋙ (perf.{w} R).trW.Q).obj A)) k
  exact le_of_eq (hk.trans ((singletonCongr e k).trans (singletonShift i _ k)))

end Generation

namespace Syzygy
open DerivedCategory LiftEnd
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
lemma fromStalk (B : ℕ → ObjectProperty C)
  [∀ n, (B n).IsStableUnderRetracts]
  (hsum : ∀ n : ℕ, ∀ U V, B n U → B n V → B n (U ⊞ V))
  (hext : ∀ n, ∀ S : ShortComplex C, S.ShortExact → B n S.X₁ → B 0 S.X₃ → B (n+1) S.X₂) (hcov : ∀ M : C, ∃ P : C, Projective P ∧ ∃ f : P ⟶ M, Epi f) (hker : ∀ S : ShortComplex C, S.ShortExact → Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) (hproj : ∀ n : ℕ, ∀ P : C, Projective P → B n P)
    (P : ObjectProperty (DerivedCategory.Bounded.{w} C)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hp : ∀ X, P X → ∃ a : ℤ, ∀ (Y : DerivedCategory.Bounded.{w} C) (n : ℤ),
      n < a → Y.obj.IsLE n → ∀ f : X ⟶ Y, f = 0)
    (A M : C) (hA : B 0 A) (n : ℕ)
    (hm : (P ⊔ ObjectProperty.singleton ((⟨(DerivedCategory.singleFunctor C 0).obj A,⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C))).triangEnvelopeIter n ((⟨(DerivedCategory.singleFunctor C 0).obj M,⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} C)))
    (U : ObjectProperty C) [U.IsClosedUnderIsomorphisms] (hu : B n ≤ U)
    (hu' : ∀ S : ShortComplex C, S.ShortExact → Projective S.X₂ → U S.X₁ → U S.X₃) :
    U M := by
  let oneTerm (A : C) (i : ℤ) : DerivedCategory.Bounded C :=
    ⟨(singleFunctor C i).obj A,⟨i,by infer_instance⟩,⟨i,by infer_instance⟩⟩

  let inc := (DerivedCategory.TStructure.t (C := C)).bounded.ι
  let H (i : ℤ) := inc ⋙ homologyFunctor C i

  let focused (i : ℤ) : ObjectProperty (DerivedCategory.Bounded.{w} C) :=
    fun X => X.obj.IsGE i ∧ X.obj.IsLE i

  let here (B : ℕ → ObjectProperty C) (n : ℕ) (i : ℤ) :
      ObjectProperty (DerivedCategory.Bounded.{w} C) :=
    fun X => focused i X ∧ B n ((H i).obj X)
  let Covers {B V : (DerivedCategory.Bounded.{w} C)} (q : B ⟶ V) (W : ObjectProperty (DerivedCategory.Bounded.{w} C)) : Prop :=
    ∀ Y, W Y → ∀ f : B ⟶ Y, ∃ g : V ⟶ Y, f = q ≫ g

  let Good {B V : (DerivedCategory.Bounded.{w} C)} (q : B ⟶ V) (W : ObjectProperty (DerivedCategory.Bounded.{w} C)) : Prop :=
    Covers q W ∧ ∀ U, W U → ∀ t : B ⟶ U⟦(1:ℤ)⟧, ∃ d : V ⟶ U⟦(1:ℤ)⟧,
      t = q ≫ d ∧ ∀ Y, W Y → ∀ f : U ⟶ Y, t ≫ f⟦(1:ℤ)⟧' = 0 → d ≫ f⟦(1:ℤ)⟧' = 0

  have goodRetract {A B V : (DerivedCategory.Bounded.{w} C)} {W : ObjectProperty (DerivedCategory.Bounded.{w} C)} {q : B ⟶ V} (h : Good q W) (r : Retract A B) :
      Good (r.i ≫ q) W := by
    constructor
    · intro Y hy f
      obtain ⟨g,hg⟩ := h.1 Y hy (r.r ≫ f)
      exact ⟨g,by rw [Category.assoc,← hg,r.retract_assoc]⟩
    · intro U hu t
      obtain ⟨d,hd,he⟩ := h.2 U hu (r.r ≫ t)
      refine ⟨d,by rw [Category.assoc,← hd,r.retract_assoc],fun Y hY f hf => he Y hY f ?_⟩
      rw [Category.assoc,hf,comp_zero]

  have combine {A B U V X : (DerivedCategory.Bounded.{w} C)} {W : ObjectProperty (DerivedCategory.Bounded.{w} C)} {u : A ⟶ U} {v : B ⟶ V} (hU : W U)
      (ha : Covers u W) (hb : Good v W)
      {a : A ⟶ X} {b : X ⟶ B} {c : B ⟶ A⟦(1:ℤ)⟧} (h : Triangle.mk a b c ∈ distTriang (DerivedCategory.Bounded.{w} C)) :
      ∃ (Z : (DerivedCategory.Bounded.{w} C)) (i : U ⟶ Z) (j : Z ⟶ V) (d : V ⟶ U⟦(1:ℤ)⟧),
        Triangle.mk i j d ∈ distTriang (DerivedCategory.Bounded.{w} C) ∧ ∃ f : X ⟶ Z, Covers f W := by
    obtain ⟨d,hd,hd'⟩ := hb.2 U hU (c ≫ u⟦(1:ℤ)⟧')
    obtain ⟨Z,i,j,hT⟩ := distinguished_cocone_triangle₂ d
    obtain ⟨q,hq,hq'⟩ := complete_distinguished_triangle_morphism₂ _ _ h hT u v hd
    change X ⟶ Z at q
    change a ≫ q = u ≫ i at hq
    change b ≫ v = q ≫ j at hq'
    refine ⟨Z,i,j,d,hT,q,?_⟩
    intro Y hy f
    obtain ⟨g,hg⟩ := ha Y hy (a ≫ f)
    have hg' : d ≫ g⟦(1:ℤ)⟧' = 0 := by
      apply hd' Y hy
      rw [Category.assoc,← Functor.map_comp,← hg,Functor.map_comp,← Category.assoc,
        show c ≫ a⟦(1:ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ h,zero_comp]
    obtain ⟨k,hk,_⟩ := complete_distinguished_triangle_morphism₂ _ _ hT (contractible_distinguished Y)
      g 0 (by rw [zero_comp]; exact hg')
    change Z ⟶ Y at k
    change i ≫ k = g ≫ 𝟙 Y at hk
    rw [Category.comp_id] at hk
    obtain ⟨m,hm⟩ : ∃ m : B ⟶ Y, f - q ≫ k = b ≫ m :=
      Triangle.yoneda_exact₂ _ h _ (by
        change a ≫ (f - q ≫ k) = 0
        rw [Preadditive.comp_sub,← Category.assoc,hq,Category.assoc,hk,hg,sub_self])
    obtain ⟨l,hl⟩ := hb.1 Y hy m
    refine ⟨j ≫ l + k,?_⟩
    rw [Preadditive.comp_add, ← Category.assoc,← hq',Category.assoc,← hl,← hm,sub_add_cancel]

  have goodSum {A B U V : (DerivedCategory.Bounded.{w} C)} {W : ObjectProperty (DerivedCategory.Bounded.{w} C)} {u : A ⟶ U} {v : B ⟶ V} (ha : Good u W) (hb : Good v W)
      [HasBinaryBiproduct A B] [HasBinaryBiproduct U V] :
      Good (biprod.map u v) W := by
    constructor
    · intro Y hy f
      obtain ⟨g,hg⟩ := ha.1 Y hy (biprod.inl ≫ f)
      obtain ⟨k,hk⟩ := hb.1 Y hy (biprod.inr ≫ f)
      refine ⟨biprod.desc g k,?_⟩
      apply biprod.hom_ext'
      · simpa using hg
      · simpa using hk
    · intro Z hz t
      obtain ⟨g,hg,hg'⟩ := ha.2 Z hz (biprod.inl ≫ t)
      obtain ⟨k,hk,hk'⟩ := hb.2 Z hz (biprod.inr ≫ t)
      refine ⟨biprod.desc g k,?_,?_⟩
      · apply biprod.hom_ext'
        · simpa using hg
        · simpa using hk
      · intro Y hy f hf
        apply biprod.hom_ext'
        · simpa using hg' Y hy f (by rw [Category.assoc,hf,comp_zero])
        · simpa using hk' Y hy f (by rw [Category.assoc,hf,comp_zero])

  let Rich (W₀ : ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)) (L : ℕ → ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)) (X : (DerivedCategory.Bounded.{w} C)) := ∃ b : ℤ, ∀ i ≤ b, ∃ V : (DerivedCategory.Bounded.{w} C), L 0 i V ∧ ∃ q : X ⟶ V, Good q (W₀ i)

  have richRetract {A B : (DerivedCategory.Bounded.{w} C)} {W₀ : ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)} {L : ℕ → ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)}
      (h : Rich W₀ L B) (r : Retract A B) : Rich W₀ L A := by
    obtain ⟨b,hb⟩ := h
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨V,hV,q,hq⟩ := hb i hi
    exact ⟨V,hV,_,goodRetract hq r⟩

  have richLayer {X : (DerivedCategory.Bounded.{w} C)} (W₀ : ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)) (L : ℕ → ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C))
    (G : ObjectProperty (DerivedCategory.Bounded.{w} C)) (hsum : ∀ i : ℤ, ∀ U V, L 0 i U → L 0 i V → L 0 i (U ⊞ V))
    (hgen : ∀ Y, G Y → ∀ j : ℤ, Rich W₀ L (Y⟦j⟧)) (hx : G.triangEnvelopeIter 0 X) : Rich W₀ L X := by
    rw [ObjectProperty.triangEnvelopeIter_zero] at hx
    obtain ⟨Z,hZ,⟨r⟩⟩ := hx
    refine richRetract ?_ r
    clear r
    induction hZ with
    | of_mem Z hz =>
      obtain ⟨U,i,e,hu⟩ := hz
      exact richRetract (hgen U hu i) (Retract.ofIso e)
    | of_isoClosure e _ ih => exact richRetract ih (Retract.ofIso e.symm)
    | of_limitPresentation p _ ih =>
      obtain ⟨a,ha⟩ := ih ⟨WalkingPair.left⟩
      obtain ⟨b,hb⟩ := ih ⟨WalkingPair.right⟩
      let A := p.diag.obj ⟨WalkingPair.left⟩
      let B := p.diag.obj ⟨WalkingPair.right⟩
      let e : A ⊞ B ≅ _ := biprod.isoProd A B ≪≫
        HasLimit.isoOfNatIso (diagramIsoPair p.diag).symm ≪≫
        (limit.isLimit _).conePointUniqueUpToIso p.isLimit
      refine richRetract ?_ (Retract.ofIso e.symm)
      refine ⟨min a b, fun i hi => ?_⟩
      obtain ⟨U,hU,u,hu⟩ := ha i (le_min_iff.mp hi).1
      obtain ⟨V,hV,v,hv⟩ := hb i (le_min_iff.mp hi).2
      exact ⟨_,hsum i U V hU hV,_,goodSum hu hv⟩

  have fromLayers {X : (DerivedCategory.Bounded.{w} C)} (W₀ : ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C)) (L : ℕ → ℤ → ObjectProperty (DerivedCategory.Bounded.{w} C))
    (G : ObjectProperty (DerivedCategory.Bounded.{w} C)) (hsum : ∀ i : ℤ, ∀ U V, L 0 i U → L 0 i V → L 0 i (U ⊞ V))
    (hgen : ∀ Y, G Y → ∀ j : ℤ, Rich W₀ L (Y⟦j⟧)) (hW : ∀ n i, L n i ≤ W₀ i)
      (hef : ∀ n i (U Z V : (DerivedCategory.Bounded.{w} C)) (a : U ⟶ Z) (b : Z ⟶ V) (c : V ⟶ U⟦(1:ℤ)⟧),
        Triangle.mk a b c ∈ distTriang (DerivedCategory.Bounded.{w} C) → L n i U → L 0 i V → L (n+1) i Z) {n : ℕ} (hx : G.triangEnvelopeIter n X) :
      ∃ b : ℤ, ∀ i ≤ b, ∃ U, L n i U ∧ ∃ q : X ⟶ U, Covers q (W₀ i) := by
    induction n generalizing X with
    | zero =>
      obtain ⟨b,hb⟩ := richLayer W₀ L G hsum hgen hx
      refine ⟨b,fun i hi => ?_⟩
      obtain ⟨U,hU,q,hq⟩ := hb i hi
      exact ⟨U,hU,q,hq.1⟩
    | succ n ih =>
      rw [ObjectProperty.triangEnvelopeIter_succ'] at hx
      obtain ⟨Z,⟨A,B,a,b,c,hT,ha,hb⟩,⟨r⟩⟩ := hx
      rw [← ObjectProperty.triangEnvelopeIter_zero] at hb
      obtain ⟨i,hi⟩ := ih ha
      obtain ⟨j,hj⟩ := richLayer W₀ L G hsum hgen hb
      refine ⟨min i j,fun m hm => ?_⟩
      obtain ⟨U,hU,u,hu⟩ := hi m (le_min_iff.mp hm).1
      obtain ⟨V,hV,v,hv⟩ := hj m (le_min_iff.mp hm).2
      obtain ⟨Y,f,g,k,hS,q,hq⟩ := combine (hW n m U hU) hu hv hT
      refine ⟨Y,hef n m U Y V f g k hS hU hV,r.i ≫ q,?_⟩
      intro J hJ t
      obtain ⟨d,hd⟩ := hq J hJ (r.r ≫ t)
      exact ⟨d,by rw [Category.assoc,← hd,r.retract_assoc]⟩
  have focusSum {X Y : (DerivedCategory.Bounded.{w} C)} {i : ℤ} (hx : focused i X) (hy : focused i Y) : focused i (X ⊞ Y) := by
    have := hx.1
    have := hx.2
    have := hy.1
    have := hy.2
    obtain ⟨M,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X.obj i
    obtain ⟨N,⟨d⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj i
    have := preservesBinaryBiproducts_of_preservesBiproducts (inc)
    have := preservesBinaryBiproducts_of_preservesBiproducts (singleFunctor C i)
    let f : (X ⊞ Y).obj ≅ (singleFunctor C i).obj (M ⊞ N) :=
      inc.mapBiprod X Y ≪≫ biprod.mapIso e d ≪≫ ((singleFunctor C i).mapBiprod M N).symm
    exact ⟨DerivedCategory.TStructure.t.isGE_of_iso f.symm i,
      DerivedCategory.TStructure.t.isLE_of_iso f.symm i⟩

  have focusShift {X : (DerivedCategory.Bounded.{w} C)} {i : ℤ} (hx : focused i X) (a : ℤ) : focused (i-a) (X⟦a⟧) := by
    have := hx.1
    have := hx.2
    let e : (X⟦a⟧).obj ≅ X.obj⟦a⟧ := (inc.commShiftIso a).app X
    have h₁ := DerivedCategory.TStructure.t.isGE_shift X.obj i a (i-a)
    have h₂ := DerivedCategory.TStructure.t.isLE_shift X.obj i a (i-a)
    exact ⟨DerivedCategory.TStructure.t.isGE_of_iso e.symm _,
      DerivedCategory.TStructure.t.isLE_of_iso e.symm _⟩

  have hereSum {X Y : (DerivedCategory.Bounded.{w} C)} {n : ℕ} {i : ℤ} (hx : here B n i X) (hy : here B n i Y) :
      here B n i (X ⊞ Y) := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (H i)
    exact ⟨focusSum hx.1 hy.1,(B n).prop_of_iso ((H i).mapBiprod X Y).symm
      (hsum n _ _ hx.2 hy.2)⟩

  have hereExt (n : ℕ) (i : ℤ) (X Z Y : DerivedCategory.Bounded.{w} C)
      (a : X ⟶ Z) (b : Z ⟶ Y) (c : Y ⟶ X⟦(1:ℤ)⟧)
      (ht : Triangle.mk a b c ∈ distTriang _) (hx : here B n i X) (hy : here B 0 i Y) :
      here B (n+1) i Z := by
    have ht' := inc.map_distinguished _ ht
    rw [Functor.mapTriangle_obj] at ht'
    refine ⟨⟨DerivedCategory.TStructure.t.isGE₂ _ ht' i hx.1.1 hy.1.1,
      DerivedCategory.TStructure.t.isLE₂ _ ht' i hx.1.2 hy.1.2⟩,?_⟩
    have := hx.1.2
    have := hy.1.1
    have h₁ : Mono ((H i).map a) :=
      (HomologySequence.exact₁ _ ht' (i-1) i).mono_g_iff.mpr
        ((Y.obj.isZero_of_isGE i (i-1) (by omega)).eq_of_src _ _)
    have h₂ : Epi ((H i).map b) :=
      (HomologySequence.exact₃ _ ht' i (i+1)).epi_f_iff.mpr
        ((X.obj.isZero_of_isLE i (i+1) (by omega)).eq_of_tgt _ _)
    exact hext n _ { exact := HomologySequence.exact₂ _ ht' i, mono_f := h₁, epi_g := h₂ } hx.2 hy.2

  have focusOne (M : C) (j : ℤ) : focused j (oneTerm M j) :=
    ⟨inferInstanceAs (((singleFunctor C j).obj M).IsGE j),
     inferInstanceAs (((singleFunctor C j).obj M).IsLE j)⟩

  let ident (M : C) (i : ℤ) :
      (H i).obj (oneTerm M i) ≅ M :=
    (singleFunctorCompHomologyFunctorIso C i).app M

  let transOne (M : C) (i a j : ℤ) (h : a + j = i) :
      (oneTerm M i)⟦a⟧ ≅ oneTerm M j :=
    ObjectProperty.isoMk _ ((inc.commShiftIso a).app _ ≪≫ ((singleFunctors C).shiftIso a j i h).app M)

  have pVan {Y : (DerivedCategory.Bounded.{w} C)} {P : C} [Projective P] {i j : ℤ} (hlt : i < j)
      (hy : focused i Y) (f : oneTerm P j ⟶ Y) : f = 0 := by
    apply ObjectProperty.hom_ext
    exact projectiveVanishing (P := P) hlt hy.2 f.hom

  have step {X : (DerivedCategory.Bounded.{w} C)} {j : ℤ} (hx : focused j X) :
      ∃ (P : C) (_ : Projective P) (Z : DerivedCategory.Bounded.{w} C)
        (a : oneTerm P j ⟶ X) (b : X ⟶ Z) (c : Z ⟶ (oneTerm P j)⟦(1:ℤ)⟧),
        Triangle.mk a b c ∈ distTriang _ ∧ focused (j-1) Z ∧
        ∃ S : ShortComplex C, S.ShortExact ∧ Projective S.X₂ ∧
          S.X₁ = (H (j-1)).obj Z ∧ S.X₃ = (H j).obj X := by
    have := hx.1
    obtain ⟨P,hP,φ,hφ⟩ := coverCoh X.obj j Projective hcov
    let a : oneTerm P j ⟶ X := ObjectProperty.homMk φ
    obtain ⟨Z,b,c,ht⟩ := distinguished_cocone_triangle a
    have ht' := inc.map_distinguished _ ht
    rw [Functor.mapTriangle_obj] at ht'
    have hl : X.obj.IsGE (j-1) := DerivedCategory.TStructure.t.isGE_of_ge X.obj (j-1) j (by omega)
    obtain ⟨hz,hz'⟩ := coneBounds j (j-1) P hx.2 hl (by omega) ht' hφ
    refine ⟨P,hP,Z,a,b,c,ht,⟨hz',hz⟩,?_⟩
    have hm := (HomologySequence.exact₃ _ ht' (j-1) j).mono_g_iff.mpr
        ((X.obj.isZero_of_isGE j (j-1) (by omega)).eq_of_src _ _)
    have hP' : Projective ((H j).obj (oneTerm P j)) :=
      Projective.of_iso (ident P j).symm hP
    exact ⟨_,{exact := HomologySequence.exact₁ _ ht' (j-1) j, mono_f := hm, epi_g := hφ},hP',rfl,rfl⟩

  have pre {X Y Z : (DerivedCategory.Bounded.{w} C)} {P : C} [Projective P] {j i : ℤ} (h : i < j)
      {a : oneTerm P j ⟶ X} {b : X ⟶ Z} {c : Z ⟶ (oneTerm P j)⟦(1:ℤ)⟧}
      (ht : Triangle.mk a b c ∈ distTriang _) {q : Z ⟶ Y} (hq : Good q (focused i)) :
      Good (b ≫ q) (focused i) := by
    constructor
    · intro U hu f
      obtain ⟨g,hg⟩ : ∃ g, f = b ≫ g := Triangle.yoneda_exact₂ _ ht f (pVan h hu (a ≫ f))
      obtain ⟨k,hk⟩ := hq.1 U hu g
      exact ⟨k,by rw [hg,hk,Category.assoc]⟩
    · intro U hu t
      obtain ⟨g,hg⟩ : ∃ g, t = b ≫ g :=
        Triangle.yoneda_exact₂ _ ht t (pVan (by omega) (focusShift hu 1) (a ≫ t))
      obtain ⟨k,hk,hk'⟩ := hq.2 U hu g
      refine ⟨k,by rw [hg,hk,Category.assoc],?_⟩
      intro V hv f hf
      apply hk' V hv f
      have hz : b ≫ g ≫ f⟦(1:ℤ)⟧' = 0 := by rw [← Category.assoc,← hg,hf]
      obtain ⟨m,hm⟩ : ∃ m, g ≫ f⟦(1:ℤ)⟧' = c ≫ m :=
        Triangle.yoneda_exact₃ _ ht _ hz
      let e := transOne P j 1 (j-1) (by omega)
      have hnil : m = 0 := by
        apply (cancel_epi e.inv).mp
        rw [comp_zero]
        exact pVan (by omega) (focusShift hv 1) _
      rw [hm,hnil,comp_zero]

  have syzygy {X : (DerivedCategory.Bounded.{w} C)} {i : ℤ} (d : ℕ) (hx : here B 0 (i+d) X) :
      ∃ V : DerivedCategory.Bounded.{w} C, here B 0 i V ∧ ∃ q : X ⟶ V, Good q (focused i) := by
    induction d generalizing X with
    | zero =>
      exact ⟨X,by simpa using hx,𝟙 _,fun _ _ f => ⟨f,(Category.id_comp _).symm⟩,
        fun _ _ t => ⟨t,(Category.id_comp _).symm,fun _ _ _ ht => ht⟩⟩
    | succ d ih =>
      obtain ⟨P,hP,Z,a,b,c,ht,hz,S,hS,hsp,h₁,h₃⟩ := step hx.1
      have hs := hker S hS hsp (by rw [h₃]; exact hx.2)
      rw [h₁] at hs
      rw [show i + (↑(d+1 : ℕ) : ℤ) - 1 = i+d by omega] at hz hs
      obtain ⟨V,hV,q,hq⟩ := ih (X := Z) ⟨hz,hs⟩
      exact ⟨V,hV,_,pre (by omega) ht hq⟩

  have richShift (A : C) (hA : B 0 A) (j : ℤ) :
      Rich focused (here B) ((oneTerm A 0)⟦j⟧) := by
    refine ⟨0-j,fun i hi => ?_⟩
    let e := transOne A 0 j (0-j) (by omega)
    refine syzygy (i := i) (0-j-i).toNat ?_
    rw [show i + ((0-j-i).toNat : ℤ) = 0-j by omega]
    exact ⟨focusShift (focusOne A 0) j,
      (B 0).prop_of_iso (((H (0-j)).mapIso e) ≪≫ ident A _).symm hA⟩

  have advance {X Y Z : (DerivedCategory.Bounded.{w} C)} {P : C} [Projective P] {j i : ℤ} (h : i < j)
      {a : oneTerm P j ⟶ X} {b : X ⟶ Z} {c : Z ⟶ (oneTerm P j)⟦(1:ℤ)⟧}
      (ht : Triangle.mk a b c ∈ distTriang _)
      {n : ℕ} (hY : here B n i Y) {q : X ⟶ Y} (hq : Covers q (focused i)) :
      ∃ V, here B n i V ∧ ∃ r : Z ⟶ V, Covers r (focused i) := by
    obtain ⟨r,hr⟩ : ∃ r, q = b ≫ r := Triangle.yoneda_exact₂ _ ht q (pVan h hY.1 (a ≫ q))
    have hf (U) (hu : focused i U) (f : Z ⟶ U) :
        ∃ (x : Y ⟶ U) (y : (oneTerm P j)⟦(1:ℤ)⟧ ⟶ U), f = r ≫ x + c ≫ y := by
      obtain ⟨x,hx⟩ := hq U hu (b ≫ f)
      have hz : b ≫ (f - r ≫ x) = 0 := by
        rw [Preadditive.comp_sub,← Category.assoc,← hr,hx,sub_self]
      obtain ⟨y,hy⟩ : ∃ y, f - r ≫ x = c ≫ y := Triangle.yoneda_exact₃ _ ht _ hz
      exact ⟨x,y,by rw [← hy,add_sub_cancel]⟩
    let e := transOne P j 1 (j-1) (by omega)
    by_cases hj : j-1 = i
    · subst i
      have hp : here B n (j-1) ((oneTerm P j)⟦(1:ℤ)⟧) :=
        ⟨focusShift (focusOne P j) 1,(B n).prop_of_iso
          (((H (j-1)).mapIso e) ≪≫ ident P _).symm (hproj n P ‹_›)⟩
      refine ⟨_,hereSum hY hp,biprod.lift r c,fun U hU f => ?_⟩
      obtain ⟨x,y,he⟩ := hf U hU f
      exact ⟨biprod.desc x y,by rw [biprod.lift_desc,he]⟩
    · refine ⟨Y,hY,r,fun U hU f => ?_⟩
      obtain ⟨x,y,he⟩ := hf U hU f
      have hy : y = 0 := by
        apply (cancel_epi e.inv).mp
        rw [comp_zero]
        exact pVan (by omega) hU _
      exact ⟨x,by rw [he,hy,comp_zero,add_zero]⟩

  have finish {X Y : (DerivedCategory.Bounded.{w} C)} (n : ℕ) (U : ObjectProperty C) (hu : B n ≤ U)
      (hu' : ∀ S : ShortComplex C, S.ShortExact → Projective S.X₂ → U S.X₁ → U S.X₃)
      {i : ℤ} (d : ℕ) (hx : focused (i+d) X)
      (hY : here B n i Y) {q : X ⟶ Y} (hq : Covers q (focused i)) :
      U ((H (i+d)).obj X) := by
    induction d generalizing X Y with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at hx ⊢
      obtain ⟨r,hr⟩ := hq X hx (𝟙 X)
      exact hu _ ((B n).prop_of_retract ⟨(H i).map q,(H i).map r,
        by rw [← Functor.map_comp,← hr,CategoryTheory.Functor.map_id]⟩ hY.2)
    | succ d ih =>
      obtain ⟨P,hP,Z,a,b,c,ht,hz,S,hS,hsp,h₁,h₃⟩ := step hx
      obtain ⟨V,hV,r,hr⟩ := advance (by omega) ht hY hq
      rw [← h₃]
      apply hu' S hS hsp
      rw [h₁]
      rw [show i + (↑(d+1 : ℕ) : ℤ) - 1 = i+d by omega] at hz ⊢
      exact ih hz hV hr

  have richVanish {X : (DerivedCategory.Bounded.{w} C)} {A : C} (hA : B 0 A) (hX : ∃ a : ℤ,
       ∀ (Y : DerivedCategory.Bounded.{w} C) (n : ℤ), n < a → Y.obj.IsLE n → ∀ f : X ⟶ Y, f = 0) :
      Rich focused (here B) X := by
    obtain ⟨a,ha⟩ := hX
    refine ⟨a-1,fun i hi => ⟨oneTerm A i,⟨focusOne A i,(B 0).prop_of_iso (ident A i).symm hA⟩,0,
      fun Y hy f => ⟨0,by rw [ha _ _ (by omega) hy.2 f,comp_zero]⟩,?_⟩⟩
    intro U hu t
    exact ⟨0,by rw [ha _ _ (by omega) (focusShift hu 1).2 t,comp_zero],fun _ _ _ _ => zero_comp⟩
  have hg (X) (hx : (P ⊔ ObjectProperty.singleton (oneTerm A 0)) X) (j : ℤ) :
      Rich focused (here B) (X⟦j⟧) := by
    rcases hx with h|h
    · exact richVanish hA (hp _ ((P.prop_shift_iff_of_isStableUnderShift X j).mpr h))
    · obtain rfl := (ObjectProperty.singleton_iff _ _).mp h
      exact richShift A hA j
  obtain ⟨b,hb⟩ := fromLayers focused (here B) _ (fun _ _ _ => hereSum)
    hg (fun _ _ _ h => h.1) (hereExt) hm
  let i := min b 0
  obtain ⟨Y,hY,q,hq⟩ := hb i (min_le_left _ _)
  have hi : i + ((-i).toNat : ℤ) = 0 := by dsimp [i]; omega
  have r := finish n U hu hu' (-i).toNat
    (X := oneTerm M 0) (by rw [hi]; exact focusOne _ _) hY hq
  rw [hi] at r
  exact U.prop_of_iso (ident M 0) r
end Syzygy

namespace Generation
open LiftEnd OMA.S_singularity_category_strong_generation_conjecture
section
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

lemma zeroEnvelope {X : C} (h : (ObjectProperty.singleton (0:C)).triangEnvelope X) : IsZero X := by
  rw [ObjectProperty.triangEnvelope,iSup_apply,iSup_Prop_eq] at h
  obtain ⟨n,hn⟩ := h
  have hm := annIter (𝟙 (𝟭 C)) (fun i => ((shiftFunctor _ i).map_isZero (isZero_zero C)).eq_of_src _ _) hn
  change (1 : End X) ^ (n+1) = 0 at hm
  rw [one_pow] at hm
  exact (IsZero.iff_id_eq_zero _).mpr hm
end

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    (T : ObjectProperty (SingularityCategory.{w} R)) [T.IsTriangulated] [T.IsStableUnderRetracts]

set_option maxHeartbeats 3000000 in
lemma moduleObstruction (hnz : ∃ X, T X ∧ ¬ IsZero X)
    (hgen : ∃ G, T G ∧ ∃ k : ℕ, T = (ObjectProperty.singleton G).triangEnvelopeIter k)
    (ht : T ≠ ⊤) :
    let resolving {C : Type (u+1)} [Category.{u} C] [Abelian C] (P : ObjectProperty C) : Prop :=
      P.IsStableUnderRetracts ∧ (∀ F, Projective F → P F) ∧
        ∀ S : ShortComplex C, S.ShortExact → (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₂ → P S.X₃ → P S.X₁)

    let boundedBy {C : Type (u+1)} [Category.{u} C] [Abelian C] (P : ObjectProperty C) (A : C) (n : ℕ) : Prop :=
      ∀ (B : ℕ → ObjectProperty C) (U : ObjectProperty C),
        (∀ j, (B j).IsStableUnderRetracts) → U.IsClosedUnderIsomorphisms →
        B 0 A → (∀ j X, Projective X → B j X) → (∀ j X Y, B j X → B j Y → B j (X ⊞ Y)) →
        (∀ S : ShortComplex C, S.ShortExact →
          (Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) ∧
          (∀ j, B j S.X₁ → B 0 S.X₃ → B (j+1) S.X₂) ∧
          (Projective S.X₂ → U S.X₁ → U S.X₃)) → B n ≤ U → P ≤ U

    let avoidsModule {R : Type u} [CommRing R] (I : Ideal R)
        (M : FGModuleCat.{u} R) (P : ObjectProperty (FGModuleCat.{u} R)) : Prop :=
      ∀ s : R, s ∉ I → ∀ Z, P Z → ∀ (a : M ⟶ Z) (b : Z ⟶ M), s • 𝟙 M ≠ a ≫ b


    let persist {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
        (M : FGModuleCat.{u} R) (P : ObjectProperty (FGModuleCat.{u} R)) : Prop :=
      ∃ W : ObjectProperty (FGModuleCat.{u} R), W M ∧
        (∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → Projective S.X₂ → W S.X₃ → W S.X₁) ∧
        ∀ X, W X → avoidsModule I X P
    ∃ (A : FGModuleCat.{u} R) (I : Ideal R) (P D : ObjectProperty (FGModuleCat.{u} R)) (n : ℕ),
      I.IsPrime ∧ resolving P ∧ resolving D ∧ P A ∧ persist I A D ∧
      persist I (FGModuleCat.of R (R ⧸ I)) P ∧ boundedBy P A n := by
  intro resolving boundedBy avoidsModule persist
  let L₀ : FGModuleCat.{u} R ⥤ DerivedCategory.Bounded.{w} (FGModuleCat.{u} R) := ((DerivedCategory.TStructure.t (C := (FGModuleCat.{u} R))).bounded.lift (DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0) (fun _ => ⟨⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩))
  let Φ₀ := L₀ ⋙ (perf.{w} R).trW.Q
  have resolvingPull (T : ObjectProperty (SingularityCategory.{w} R)) [T.IsTriangulated] [T.IsStableUnderRetracts] : resolving (T.inverseImage (Φ₀)) := by
    have hiso : (perf.{w} R).IsClosedUnderIsomorphisms :=
      ⟨fun e ⟨K,hK,⟨eK⟩⟩ => ⟨K,hK,⟨(ObjectProperty.ι _).mapIso e.symm ≪≫ eK⟩⟩⟩
    let F := Φ₀
    have hstable : (T.inverseImage F).IsStableUnderRetracts := by
      constructor
      intro X Y r hy
      exact T.prop_of_retract ⟨F.map r.i,F.map r.r,by rw [← F.map_comp,r.retract,CategoryTheory.Functor.map_id]⟩ hy
    refine ⟨hstable,?_,?_⟩
    · intro M hM
      obtain ⟨P,hP,f,hf⟩ := fgCover R M
      apply (T.inverseImage F).prop_of_retract (Y := P) ⟨Projective.factorThru (𝟙 M) f,f,by simp⟩
      exact T.prop_of_isZero (vanish (perf.{w} R) (perf.{w} R).trW.Q (perfOne R P hP 0))
    · intro S hS
      obtain ⟨c,hc⟩ := stalkExact.{w} hS
      have ht := (perf.{w} R).trW.Q.map_distinguished _ hc
      rw [Functor.mapTriangle_obj] at ht
      exact ⟨T.ext_of_isTriangulatedClosed₂ _ ht, T.ext_of_isTriangulatedClosed₃ _ ht,
        T.ext_of_isTriangulatedClosed₁ _ ht⟩


  have persistPull (T : ObjectProperty (SingularityCategory.{w} R)) [T.IsTriangulated] [T.IsStableUnderRetracts] (I : Ideal R) (M : FGModuleCat.{u} R)
      (h : ∀ s : R, s ∉ I → ∀ Z, T Z → ∀ (a : (Φ₀).obj M ⟶ Z) (b : Z ⟶ (Φ₀).obj M),
         s • 𝟙 ((Φ₀).obj M) ≠ a ≫ b) :
      persist I M (T.inverseImage (Φ₀)) := by
    let F := Φ₀
    let D := (ObjectProperty.singleton (0 : SingularityCategory.{w} R)).triangEnvelope
    have : L₀.Additive := stalkAdd
    have : Functor.Linear R L₀ := stalkLinear R
    have hlin := shiftLinear.{w} R
    refine ⟨fun X => ∃ i : ℤ, Nonempty ((F.obj X)⟦i⟧ ≅ F.obj M),
      ⟨0,⟨(shiftFunctorZero _ ℤ).app _⟩⟩,?_,?_⟩
    · rintro S hS hp ⟨i,⟨e⟩⟩
      obtain ⟨c,hc⟩ := stalkExact.{w} hS
      have ht := (perf.{w} R).trW.Q.map_distinguished _ hc
      rw [Functor.mapTriangle_obj] at ht
      obtain ⟨d,hd⟩ : ∃ d, Triangle.mk (F.map S.f) (F.map S.g) d ∈ distTriang _ := ⟨_,ht⟩
      have hz : IsZero (F.obj S.X₂) := zeroEnvelope ((resolvingPull D).2.1 _ hp)
      have hdi : IsIso d := (Triangle.isZero₂_iff_isIso₃ _ hd).mp hz
      exact ⟨1+i,⟨(shiftFunctorAdd _ (1:ℤ) i).app _ ≪≫
        (shiftFunctor _ i).mapIso (asIso d).symm ≪≫ e⟩⟩
    · rintro X ⟨i,⟨e⟩⟩ s hs Z hZ a b hab
      let L := F ⋙ shiftFunctor _ i
      have hu : T (L.obj Z) := (T.prop_shift_iff_of_isStableUnderShift _ i).mpr hZ
      apply h s hs (L.obj Z) hu (e.inv ≫ L.map a) (L.map b ≫ e.hom)
      have ht := congrArg L.map hab
      rw [Functor.map_smul,CategoryTheory.Functor.map_id,Functor.map_comp] at ht
      rw [Category.assoc,← Category.assoc (L.map a),← ht]
      simp
  obtain ⟨A,k,hA,he⟩ := moduleGenerator R T hgen
  obtain ⟨I,hI,ha,_,hb⟩ := primeObstruction R T hnz he ht
  let F := Φ₀
  let D := (ObjectProperty.singleton (0 : SingularityCategory.{w} R)).triangEnvelope
  have : L₀.Additive := stalkAdd
  have : Functor.Linear R L₀ := stalkLinear R
  refine ⟨A,I,T.inverseImage F,D.inverseImage F,2*k+2,hI,resolvingPull T,
    resolvingPull D,hA,persistPull D I A ?_,persistPull T I _ hb,?_⟩
  · intro s hs Z hZ a b hab
    apply hs
    apply ha
    rw [RingHom.mem_ker,Algebra.algebraMap_eq_smul_one]
    rw [(zeroEnvelope hZ).eq_of_tgt a 0,zero_comp] at hab
    exact hab
  · intro B U hB hU hA' hp hsum hS hu M hM
    have hi : (perf.{w} R).IsClosedUnderIsomorphisms :=
      ⟨fun e ⟨K,hK,⟨eK⟩⟩ => ⟨K,hK,⟨(ObjectProperty.ι _).mapIso e.symm ≪≫ eK⟩⟩⟩
    have ho (Y : FGModuleCat.{u} R) : ∃ P, Projective P ∧ ∃ f : P ⟶ Y, Epi f := by
      obtain ⟨P,hP,f,hf⟩ := fgCover R Y
      exact ⟨P,fgProj R P hP,f,hf⟩
    apply Syzygy.fromStalk B hsum (fun j S h => (hS S h).2.1 j) ho
      (fun S h => (hS S h).1) hp (perf.{w} R) (perfVanishing R) A M hA' (2*k+2) _ U hu
      (fun S h => (hS S h).2.2)
    exact liftLayers (perf.{w} R) (perf.{w} R).trW.Q (M := (⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0).obj A,⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} (FGModuleCat.{u} R)))
      (X := (⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0).obj M,⟨0,by infer_instance⟩,⟨0,by infer_instance⟩⟩ : DerivedCategory.Bounded.{w} (FGModuleCat.{u} R))) (he _ hM)
end Generation

/-! ### Passing to a countable local ring

For a set of entries consisting of ring elements, modules, their elements and maps,
a requirement can be imposed by closing under a countable-valued operation on finite
lists. The following lemmas give the rules for combining these operations.
-/

namespace Hull

variable {α : Type u}
lemma en_and {P Q : Set α → Prop} (hP : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) P) (hQ : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) Q) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => P S ∧ Q S) := by
  obtain ⟨f,hf,p⟩ := hP
  obtain ⟨g,hg,q⟩ := hQ
  refine ⟨fun x => f x ∪ g x,fun x => (hf x).union (hg x),fun S h => ⟨p S ?_,q S ?_⟩⟩
  · intro l hl
    exact Set.Subset.trans Set.subset_union_left (h l hl)
  · intro l hl
    exact Set.Subset.trans Set.subset_union_right (h l hl)

lemma en_mono {P Q : Set α → Prop} (h : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) P) (hp : ∀ S, P S → Q S) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) Q := by
  obtain ⟨f,hf,p⟩ := h
  exact ⟨f,hf,fun S h => hp S (p S h)⟩

lemma en_all {ι : Type v} [Countable ι] {P : ι → Set α → Prop}
    (hp : ∀ i, (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (P i)) : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => ∀ i, P i S) := by
  dsimp only at hp
  choose f hf h using hp
  exact ⟨fun l => ⋃ i, f i l,fun l => Set.countable_iUnion (fun i => hf i l),
    fun S hs i => h i S (fun l hl => Set.Subset.trans (Set.subset_iUnion (fun i => f i l) i)
      (hs l hl))⟩

lemma en_when_mem {ι : Type v} (a : ι → α) (ha : Function.Injective a)
    {P : ι → Set α → Prop} (hp : ∀ i, (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (P i)) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => ∀ i, a i ∈ S → P i S) := by
  classical
  dsimp only at hp
  choose f hf h using hp
  let F (l : List α) := match l with
    | [] => ∅
    | b::r => if e : ∃ i, a i = b then f e.choose r else ∅
  refine ⟨F,?_,?_⟩
  · rintro (_|⟨b,r⟩)
    · exact Set.countable_empty
    · dsimp [F]
      split
      · apply hf
      · exact Set.countable_empty
  · intro S hs i hi
    apply h i S
    intro l hl
    have h' := hs (a i :: l) (by simpa using And.intro hi hl)
    have e : ∃ j, a j = a i := ⟨i,rfl⟩
    simpa only [F,dif_pos e,ha e.choose_spec] using h'

lemma en_request (a : α) : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => a ∈ S) :=
  ⟨fun _ => {a},fun _ => Set.countable_singleton a,
    fun _ hs => hs [] (by simp) (Set.mem_singleton a)⟩

lemma en_imp {p : Prop} {P : Set α → Prop} (h : p → (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) P) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => p → P S) := by
  by_cases hp : p
  · exact en_mono (h hp) (fun _ h' _ => h')
  · exact ⟨fun _ => ∅,fun _ => Set.countable_empty,fun _ _ h => (hp h).elim⟩

lemma en_have_set {P : Set α → Prop} (e : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) P) :
    ∃ S : Set α, S.Countable ∧ P S := by
  classical
  obtain ⟨f,hf,h⟩ := e
  let step (s : Set α) := s ∪ ⋃ l : List s, f (l.map Subtype.val)
  let T (n : ℕ) := step^[n] ∅
  have hT : Monotone T := monotone_nat_of_le_succ (by
    intro n
    change step^[n] ∅ ⊆ step^[n+1] ∅
    rw [Function.iterate_succ_apply']
    exact Set.subset_union_left)
  have ct : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih =>
      have := Set.countable_coe_iff.mpr ih
      change (step^[n+1] ∅).Countable
      rw [Function.iterate_succ_apply']
      exact ih.union (Set.countable_iUnion (fun l : List (T n) => hf _))
  refine ⟨⋃ n, T n, Set.countable_iUnion ct,h _ ?_⟩
  intro l hl
  have hb : ∃ n, ∀ x ∈ l, x ∈ T n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hl a (by simp))
      obtain ⟨n,hn⟩ := ih (fun x hx => hl x (by simp [hx]))
      exact ⟨max m n,by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hT (le_max_left _ _) hm
        · exact hT (le_max_right _ _) (hn x hx)⟩
  obtain ⟨n,hn⟩ := hb
  let l' : List (T n) := l.attach.map (fun x => ⟨x.1,hn x.1 x.2⟩)
  have he : l'.map Subtype.val = l := by simp [l',Function.comp_def]
  apply Set.Subset.trans _ (Set.subset_iUnion T (n+1))
  change f l ⊆ step^[n+1] ∅
  rw [Function.iterate_succ_apply']
  intro x hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨l',by rwa [he]⟩)

lemma en_tuple {ι : Type v} (a : ι → α) (ha : Function.Injective a)
    {n : ℕ} {P : (Fin n → ι) → Set α → Prop} (hp : ∀ i, (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (P i)) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => ∀ i : Fin n → ι, (∀ j, a (i j) ∈ S) → P i S) := by
  induction n with
  | zero =>
    let z : Fin 0 → ι := Fin.elim0
    exact en_mono (hp z) (by
      intro S h i _
      rw [Subsingleton.elim i z]
      exact h)
  | succ n ih =>
    have ht := en_when_mem a ha
      (P := fun z S => ∀ i : Fin n → ι, (∀ j, a (i j) ∈ S) → P (Fin.cons z i) S)
      (fun z => ih (P := fun i => P (Fin.cons z i)) (fun i => hp _))
    apply en_mono ht
    intro S h i hi
    simpa only [Fin.cons_self_tail] using h (i 0) (hi 0) (Fin.tail i) (fun j => hi j.succ)

lemma en_ex {ι : Type v} {P : ι → Set α → Prop} (h : ∃ i, (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (P i)) :
    (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun S => ∃ i, P i S) := by
  obtain ⟨i,hi⟩ := h
  exact en_mono hi fun _ h' => ⟨i,h'⟩

lemma en_pure {p : Prop} (h : p) : (fun P : Set α → Prop => ∃ F : List α → Set α, (∀ x, (F x).Countable) ∧ ∀ S : Set α, (∀ l : List α, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S) (fun _ : Set α => p) :=
  ⟨fun _ => ∅,fun _ => Set.countable_empty,fun _ _ => h⟩

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
lemma projRetr {C : Type*} [Category* C] {X Y : C} (r : Retract X Y) (h : Projective Y) :
    Projective X := by
  constructor
  intro E B f e he
  exact ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e,by simp⟩

lemma fgPresent (A : FGModuleCat.{u} R) :
    ∃ (m n : ℕ) (f : (FGModuleCat.of R (Fin m → R)) ⟶ (FGModuleCat.of R (Fin n → R))) (g : (FGModuleCat.of R (Fin n → R)) ⟶ A),
      Function.Exact f g ∧ Function.Surjective g := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R A
  obtain ⟨m,h,hh⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  let f := (LinearMap.ker g).subtype.comp h
  refine ⟨m,n,ObjectProperty.homMk (ModuleCat.ofHom f),ObjectProperty.homMk (ModuleCat.ofHom g),?_,hg⟩
  intro y
  change g y = 0 ↔ ∃ x, f x = y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := hh ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · rintro ⟨x,rfl⟩
    exact (h x).property

lemma epiOfSurj {X Y : FGModuleCat.{u} R} (f : X ⟶ Y) (h : Function.Surjective f) : Epi f :=
  (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr h)

lemma freeProjective (n : ℕ) : Projective ((FGModuleCat.of R (Fin n → R))) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hs : Function.Surjective e.hom.hom :=
    (ModuleCat.epi_iff_surjective _).1
      (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map e)))
  have : Module.Projective R ((FGModuleCat.of R (Fin n → R))) := inferInstanceAs (Module.Projective R (Fin n → R))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom hs
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; exact hg⟩

lemma fgPair {X Y Z : FGModuleCat.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact) ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let i := forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)
  constructor
  · rintro ⟨h,hS⟩
    let D := ShortComplex.mk f g h
    have : Mono f := hS.mono_f
    have : Epi g := hS.epi_g
    have he : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom :=
      (D.map i).moduleCat_exact_iff_range_eq_ker.mp ((D.exact_map_iff_of_faithful i).mpr hS.exact)
    refine ⟨(ModuleCat.mono_iff_injective (i.map f)).mp inferInstance,
      (ModuleCat.epi_iff_surjective (i.map g)).mp inferInstance,?_⟩
    intro y
    change y ∈ LinearMap.ker g.hom.hom ↔ y ∈ LinearMap.range f.hom.hom
    rw [he]
  · rintro ⟨hf,hg,hex⟩
    have hz : f ≫ g = 0 := by
      ext x
      exact (hex _).mpr ⟨x,rfl⟩
    let D := ShortComplex.mk f g hz
    have h : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom := by
      ext y
      exact (hex y).symm
    have hm : Mono D.f := i.mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hf)
    have hp : Epi D.g := epiOfSurj g hg
    exact ⟨hz,ShortComplex.ShortExact.mk ((D.exact_map_iff_of_faithful i).mp
      ((D.map i).moduleCat_exact_iff_range_eq_ker.mpr h))⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma extract (A : FGModuleCat.{u} R) (n : ℕ) :
    let resolving {C : Type (u+1)} [Category.{u} C] [Abelian C] (P : ObjectProperty C) : Prop :=
      P.IsStableUnderRetracts ∧ (∀ F, Projective F → P F) ∧
        ∀ S : ShortComplex C, S.ShortExact → (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₂ → P S.X₃ → P S.X₁)

    let boundedBy {C : Type (u+1)} [Category.{u} C] [Abelian C] (P : ObjectProperty C) (A : C) (n : ℕ) : Prop :=
      ∀ (B : ℕ → ObjectProperty C) (U : ObjectProperty C),
        (∀ j, (B j).IsStableUnderRetracts) → U.IsClosedUnderIsomorphisms →
        B 0 A → (∀ j X, Projective X → B j X) → (∀ j X Y, B j X → B j Y → B j (X ⊞ Y)) →
        (∀ S : ShortComplex C, S.ShortExact →
          (Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) ∧
          (∀ j, B j S.X₁ → B 0 S.X₃ → B (j+1) S.X₂) ∧
          (Projective S.X₂ → U S.X₁ → U S.X₃)) → B n ≤ U → P ≤ U

    let avoidsModule {R : Type u} [CommRing R] (I : Ideal R)
        (M : FGModuleCat.{u} R) (P : ObjectProperty (FGModuleCat.{u} R)) : Prop :=
      ∀ s : R, s ∉ I → ∀ Z, P Z → ∀ (a : M ⟶ Z) (b : Z ⟶ M), s • 𝟙 M ≠ a ≫ b


    let persist {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
        (M : FGModuleCat.{u} R) (P : ObjectProperty (FGModuleCat.{u} R)) : Prop :=
      ∃ W : ObjectProperty (FGModuleCat.{u} R), W M ∧
        (∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → Projective S.X₂ → W S.X₃ → W S.X₁) ∧
        ∀ X, W X → avoidsModule I X P


    let resolvingSmall {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C) : Prop :=
      P.IsStableUnderRetracts ∧ (∀ F, Projective F → P F) ∧
        ∀ S : ShortComplex C, S.ShortExact → (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₂ → P S.X₃ → P S.X₁)

    let avoidsModuleSmall {R : Type} [CommRing R] (I : Ideal R)
        (M : FGModuleCat.{0} R) (P : ObjectProperty (FGModuleCat.{0} R)) : Prop :=
      ∀ s : R, s ∉ I → ∀ Z, P Z → ∀ (a : M ⟶ Z) (b : Z ⟶ M), s • 𝟙 M ≠ a ≫ b


    let persistSmall {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
        (M : FGModuleCat.{0} R) (P : ObjectProperty (FGModuleCat.{0} R)) : Prop :=
      ∃ W : ObjectProperty (FGModuleCat.{0} R), W M ∧
        (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact → Projective S.X₂ → W S.X₃ → W S.X₁) ∧
        ∀ X, W X → avoidsModuleSmall I X P


    let limited {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C) (A : C) (n : ℕ) : Prop :=
      ∀ (B : ℕ → ObjectProperty C) (U : ObjectProperty C),
        (∀ j, (B j).IsStableUnderRetracts) → U.IsStableUnderRetracts →
        B 0 A → (∀ j X, Projective X → B j X) → (∀ j X Y, B j X → B j Y → B j (X ⊞ Y)) →
        (∀ S : ShortComplex C, S.ShortExact →
          (Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) ∧
          (∀ j, B j S.X₁ → B 0 S.X₃ → B (j+1) S.X₂) ∧
          (Projective S.X₂ → U S.X₁ → U S.X₃)) → B n ≤ U → P ≤ U
    ∀ {P D : ObjectProperty (FGModuleCat.{u} R)} {I : Ideal R},
      I.IsPrime → resolving P → resolving D → P A →
      persist I A D → persist I (FGModuleCat.of R (R ⧸ I)) P → boundedBy P A n →
    ∃ (K : Type) (_ : CommRing K) (_ : IsNoetherianRing K) (_ : IsLocalRing K) (_ : Countable K)
      (M : FGModuleCat.{0} K) (J : Ideal K) (P' D' : ObjectProperty (FGModuleCat.{0} K)),
       J.IsPrime ∧ resolvingSmall P' ∧ resolvingSmall D' ∧ P' M ∧ persistSmall J M D' ∧
       persistSmall J (FGModuleCat.of K (K ⧸ J)) P' ∧ limited P' M n := by
  intro resolving boundedBy avoidsModule persist resolvingSmall avoidsModuleSmall persistSmall limited P D I hI hp hd hA h₁ h₂ hb
  classical
  let Entry : Type (u+1) := R ⊕ FGModuleCat.{u} R ⊕
      (Σ M : FGModuleCat.{u} R, M) ⊕ (Σ M N : FGModuleCat.{u} R, M ⟶ N)
  let Enforce := (fun P : Set Entry → Prop => ∃ F : List Entry → Set Entry, (∀ x, (F x).Countable) ∧ ∀ S : Set Entry, (∀ l : List Entry, (∀ a ∈ l, a ∈ S) → F l ⊆ S) → P S)
  let Sc (S : Set (Entry)) (x : R) := Sum.inl x ∈ S
  let Ob (S : Set (Entry)) (M : FGModuleCat.{u} R) := Sum.inr (Sum.inl M) ∈ S
  let El (S : Set (Entry)) (M : FGModuleCat.{u} R) (x : M) :=
    Sum.inr (Sum.inr (Sum.inl ⟨M,x⟩)) ∈ S
  let Ar (S : Set (Entry)) {M N : FGModuleCat.{u} R} (f : M ⟶ N) :=
    Sum.inr (Sum.inr (Sum.inr ⟨M,N,f⟩)) ∈ S

  have scalarBind {P : R → Set (Entry) → Prop} (h : ∀ r, Enforce (P r)) :
      Enforce (fun S => ∀ r, Sc S r → P r S) :=
    en_when_mem _ Sum.inl_injective h

  have objectBind {P : FGModuleCat.{u} R → Set (Entry) → Prop} (h : ∀ X, Enforce (P X)) :
      Enforce (fun S => ∀ X, Ob S X → P X S) :=
    en_when_mem (α := Entry) (fun X => Sum.inr (Sum.inl X)) (by intro a b h; simpa [Entry] using h) h

  have elementBind {M : FGModuleCat.{u} R} {P : M → Set (Entry) → Prop}
      (h : ∀ x, Enforce (P x)) : Enforce (fun S => ∀ x, El S M x → P x S) :=
    en_when_mem (α := Entry) (fun x => Sum.inr (Sum.inr (Sum.inl ⟨M,x⟩))) (by intro a b h; simpa [Entry] using h) h

  have arrowBind {M N : FGModuleCat.{u} R} {P : (M ⟶ N) → Set (Entry) → Prop}
      (h : ∀ f, Enforce (P f)) : Enforce (fun S => ∀ f, Ar S f → P f S) :=
    en_when_mem (α := Entry) (fun f => Sum.inr (Sum.inr (Sum.inr ⟨M,N,f⟩))) (by intro a b h; simpa [Entry] using h) h

  let Arithmetic (S : Set (Entry)) : Prop :=
    Sc S 0 ∧ Sc S 1 ∧
    (∀ a, Sc S a → Sc S (-a) ∧ (IsUnit a → ∃ b, Sc S b ∧ a*b=1) ∧
      ∀ b, Sc S b → Sc S (a+b) ∧ Sc S (a*b)) ∧
    ∀ n : ℕ, ∀ v : Fin n → R, (∀ i, Sc S (v i)) →
      ∀ y, Sc S y → y ∈ Ideal.span (Set.range v) →
        ∃ c : Fin n → R, (∀ i, Sc S (c i)) ∧ ∑ i, c i * v i = y

  have en_sc (r : R) : Enforce (fun S => Sc S r) := en_request (Sum.inl r)

  have arith : Enforce (Arithmetic) := by
    unfold Arithmetic
    refine en_and (en_sc _) (en_and (en_sc _) (en_and ?_ ?_))
    · refine scalarBind fun a => en_and (en_sc _) (en_and (en_imp ?_) ?_)
      · intro h
        obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
        exact en_ex ⟨b,en_and (en_sc _) (en_pure hb)⟩
      · exact scalarBind fun b => en_and (en_sc _) (en_sc _)
    · refine en_all fun n =>
        en_tuple (α := Entry) Sum.inl Sum.inl_injective fun v =>
          scalarBind fun y => en_imp ?_
      intro h
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
      exact en_ex ⟨c,en_and (en_all fun _ => en_sc _) (en_pure hc)⟩
  let subRing {S : Set (Entry)} (h : Arithmetic S) : Subring R :=
    {
      carrier := Sc S
      zero_mem' := h.1
      one_mem' := h.2.1
      neg_mem' := fun {_} ha => (h.2.2.1 _ ha).1
      add_mem' := fun {_ _} ha hb => ((h.2.2.1 _ ha).2.2 _ hb).1
      mul_mem' := fun {_ _} ha hb => ((h.2.2.1 _ ha).2.2 _ hb).2 }

  have localPull {S : Set (Entry)} (h : Arithmetic S) {K : Type} [CommRing K] (κ : K →+* R) (hin : Function.Injective κ) (he : ∀ r, Sc S r ↔ ∃ x, κ x = r) : IsLocalRing K := by
    have : Nontrivial K := ⟨⟨0,1,fun e => zero_ne_one ((map_zero κ).symm.trans ((congrArg κ e).trans (map_one κ)))⟩⟩
    have aux (x : K) (hx : x ∈ nonunits K) : κ x ∈ nonunits R := by
      rw [mem_nonunits_iff] at hx ⊢
      intro hu
      obtain ⟨y,hy,hy'⟩ := (h.2.2.1 _ ((he _).mpr ⟨x,rfl⟩)).2.1 hu
      obtain ⟨b,rfl⟩ := (he y).mp hy
      exact hx (isUnit_iff_exists_inv.mpr ⟨b,hin (by rw [map_mul,hy',map_one])⟩)
    apply IsLocalRing.of_nonunits_add
    intro a b ha hb
    rw [mem_nonunits_iff]
    intro hu
    have := hu.map κ
    rw [map_add] at this
    exact (mem_nonunits_iff.mp (IsLocalRing.nonunits_add (aux a ha) (aux b hb))) this

  have noethPull {S : Set (Entry)} (h : Arithmetic S) {K : Type} [CommRing K] (κ : K →+* R) (hin : Function.Injective κ) (he : ∀ r, Sc S r ↔ ∃ x, κ x = r) : IsNoetherianRing K := by
    classical
    apply isNoetherianRing_iff.mpr
    apply isNoetherian_def.mpr
    intro I
    let T := κ '' (I : Set K)
    obtain ⟨s,hs,hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) T).mp
        (IsNoetherian.noetherian _)
    let g : Fin s.card → R := fun i => (s.equivFin.symm i).val
    have hg : Set.range g = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (s.equivFin.symm i).property
      · intro hx
        exact ⟨s.equivFin ⟨x,hx⟩,by simp [g]⟩
    have hg' (i : Fin s.card) : ∃ k ∈ I, κ k = g i :=
      hs (by rw [← hg]; exact Set.mem_range_self _)
    choose f hf hκ using hg'
    apply Submodule.fg_iff_exists_fin_generating_family.mpr
    refine ⟨s.card,f,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact hf i
    · intro x hx
      have ht : κ x ∈ Ideal.span (Set.range g) := by
        change κ x ∈ Submodule.span R _
        rw [hg,← hs']
        exact Submodule.subset_span (show κ x ∈ T from ⟨x,hx,rfl⟩)
      obtain ⟨c,hc,hc'⟩ := h.2.2.2 _ g (fun i => (he _).mpr ⟨_,hκ i⟩)
        _ ((he _).mpr ⟨x,rfl⟩) ht
      choose b hb using fun i => (he _).mp (hc i)
      apply (Submodule.mem_span_range_iff_exists_fun K).mpr
      exact ⟨b,hin (by simp only [smul_eq_mul,map_sum,map_mul,hb,hκ,hc'])⟩

  have smallRing {S : Set (Entry)} (hs : S.Countable) (ha : Arithmetic S) :
      ∃ (K : Type) (_ : CommRing K) (_ : IsLocalRing K) (_ : IsNoetherianRing K) (_ : Countable K)
        (κ : K →+* R), Function.Injective κ ∧ ∀ r, Sc S r ↔ ∃ x, κ x = r := by
    classical
    let V := subRing ha
    have : Countable V := Set.countable_coe_iff.mpr (hs.preimage (f := Sum.inl) Sum.inl_injective)
    let K := Shrink.{0} V
    let e : K ≃ V := (equivShrink.{0} V).symm
    letI := e.commRing
    let k : K →+* R :=
      { toFun := fun x => (e x).val
        map_zero' := by change (e (e.symm 0)).val = 0; simp
        map_one' := by change (e (e.symm 1)).val = 1; simp
        map_mul' := by intro x y; change (e (e.symm (e x * e y))).val = _; simp
        map_add' := by intro x y; change (e (e.symm (e x + e y))).val = _; simp }
    have hi : Function.Injective k := Subtype.val_injective.comp e.injective
    have hm (r : R) : Sc S r ↔ ∃ x, k x = r := by
      constructor
      · intro hr
        exact ⟨e.symm ⟨r,hr⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
      · rintro ⟨x,rfl⟩
        exact (e x).property
    exact ⟨K,_,localPull ha k hi hm,noethPull ha k hi hm,e.injective.countable,k,hi,hm⟩
  have en_ob (M : FGModuleCat.{u} R) : Enforce (fun S => Ob S M) :=
    en_request _
  have en_el {M : FGModuleCat.{u} R} (x : M) : Enforce (fun S => El S M x) :=
    en_request _
  have en_ar {M N : FGModuleCat.{u} R} (f : M ⟶ N) : Enforce (fun S => Ar S f) :=
    en_request _

  have vectorBind {M : FGModuleCat.{u} R} {n : ℕ} {P : (Fin n → M) → Set (Entry) → Prop} (h : ∀ x, Enforce (P x)) :
      Enforce (fun S => ∀ x : Fin n → M, (∀ i, El S M (x i)) → P x S) :=
    en_tuple (α := Entry) (fun x => Sum.inr (Sum.inr (Sum.inl ⟨M,x⟩)))
      (by intro a b h; simpa [Entry] using h) h

  let BasisData (S : Set (Entry)) (M : FGModuleCat.{u} R) : Prop :=
    ∃ (n : ℕ) (x : Fin n → M), Submodule.span R (Set.range x) = ⊤ ∧
      (∀ i, El S M (x i)) ∧
      ∀ y, El S M y → ∃ c : Fin n → R, (∀ i, Sc S (c i)) ∧ ∑ i, c i • x i = y

  let Acts (S : Set (Entry)) (M : FGModuleCat.{u} R) : Prop :=
    El S M 0 ∧ (∀ x, El S M x → El S M (-x) ∧ (∀ y, El S M y → El S M (x+y)) ∧
      ∀ s, Sc S s → El S M (s • x)) ∧ BasisData S M

  have acts (M : FGModuleCat.{u} R) : Enforce (fun S => Acts S M) := by
    unfold Acts
    refine en_and (en_el _) (en_and ?_ ?_)
    · exact elementBind fun x => en_and (en_el _) (en_and (elementBind fun _ => en_el _)
        (scalarBind fun _ => en_el _))
    · obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
      unfold BasisData
      refine en_ex ⟨n,en_ex ⟨x,en_and (en_pure hx)
        (en_and (en_all (fun _ => en_el _)) (elementBind ?_))⟩⟩
      intro y
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
          (show y ∈ Submodule.span R (Set.range x) by rw [hx]; trivial)
      exact en_ex ⟨c,en_and (en_all (fun _ => en_sc _)) (en_pure hc)⟩

  have mapExists {M N : FGModuleCat.{u} R} {n : ℕ} (x : Fin n → M) (y : Fin n → N)
      (hg : Submodule.span R (Set.range x) = ⊤)
      (hr : ∀ c : Fin n → R, ∑ i, c i • x i = 0 → ∑ i, c i • y i = 0) :
      ∃ f : M ⟶ N, ∀ i, f (x i) = y i := by
    let a := Fintype.linearCombination R x
    let b := Fintype.linearCombination R y
    have h : LinearMap.ker a ≤ LinearMap.ker b := fun c hc => hr c hc
    let g := (LinearMap.ker a).liftQ b h
    have hs : Function.Surjective a := LinearMap.range_eq_top.mp
      ((Fintype.range_linearCombination _ _).trans hg)
    let e := a.quotKerEquivOfSurjective hs
    let f := g.comp e.symm.toLinearMap
    refine ⟨ObjectProperty.homMk (ModuleCat.ofHom f),?_⟩
    have hi (c : Fin n → R) : f (a c) = b c := by
      change g (e.symm (e ((LinearMap.ker a).mkQ c))) = _
      rw [e.symm_apply_apply]
      rfl
    intro i
    change f (x i) = y i
    simpa [a,b,Fintype.linearCombination_apply,Pi.single_apply] using hi (Pi.single i 1)

  let MapData (S : Set (Entry)) (M N : FGModuleCat.{u} R) : Prop :=
    ∀ (n : ℕ) (x : Fin n → M), (∀ i, El S M (x i)) →
      ∀ y : Fin n → N, (∀ i, El S N (y i)) →
      Submodule.span R (Set.range x) = ⊤ →
      (∀ c : Fin n → R, (∀ i, Sc S (c i)) → ∑ i, c i • x i = 0 → ∑ i, c i • y i = 0) →
      ∃ f : M ⟶ N, Ar S f ∧ ∀ i, f (x i) = y i

  have maps (M N : FGModuleCat.{u} R) : Enforce (fun S => MapData S M N) := by
    unfold MapData
    refine en_all fun n => vectorBind fun x => vectorBind fun y => en_imp ?_
    intro hx
    by_cases h : ∀ c : Fin n → R, ∑ i, c i • x i = 0 → ∑ i, c i • y i = 0
    · obtain ⟨f,hf⟩ := mapExists x y hx h
      exact en_mono (en_ar f) fun _ h' _ => ⟨f,h',hf⟩
    · push Not at h
      obtain ⟨c,hx,hy⟩ := h
      exact en_mono (en_all fun i => en_sc (c i)) fun S hc e => (hy (e c hc hx)).elim

  let ImageData {M N : FGModuleCat.{u} R} (S : Set (Entry)) (f : M ⟶ N) : Prop :=
    (∀ x, El S M x → El S N (f x)) ∧
    (∀ y, El S N y → (∃ x, f x = y) → ∃ x, El S M x ∧ f x = y) ∧
    ((∀ x, El S M x → f x = 0 → x = 0) → ∀ x, f x = 0 → x = 0) ∧
    ((∀ y, El S N y → ∃ x, f x = y) → Function.Surjective f)

  have imageData {M N : FGModuleCat.{u} R} (f : M ⟶ N) : Enforce (fun S => ImageData S f) := by
    unfold ImageData
    refine en_and (elementBind fun _ => en_el _) (en_and (elementBind ?_) (en_and ?_ ?_))
    · intro y
      refine en_imp ?_
      rintro ⟨x,hx⟩
      exact en_mono (en_el x) fun _ h => ⟨x,h,hx⟩
    · by_cases h : ∀ x, f x = 0 → x = 0
      · exact en_mono (en_pure (α := Entry) h) fun _ h _ => h
      push Not at h
      obtain ⟨x,hx,hn⟩ := h
      exact en_mono (en_el x) fun _ e h => (hn (h x e hx)).elim
    · by_cases h : Function.Surjective f
      · exact en_mono (en_pure (α := Entry) h) fun _ h _ => h
      unfold Function.Surjective at h
      push Not at h
      obtain ⟨y,hy⟩ := h
      apply en_mono (en_el y)
      intro S e h
      obtain ⟨x,hx⟩ := h y e
      exact (hy x hx).elim

  let ExactData {M N : FGModuleCat.{u} R} (S : Set (Entry)) {L : FGModuleCat.{u} R} (f : M ⟶ N) (g : N ⟶ L) : Prop :=
    (∀ y, El S N y → (g y = 0 ↔ ∃ x, f x = y)) → Function.Exact f g

  have exactData {M N : FGModuleCat.{u} R} {L : FGModuleCat.{u} R} (f : M ⟶ N) (g : N ⟶ L) :
      Enforce (fun S => ExactData S f g) := by
    by_cases h : Function.Exact f g
    · exact en_mono (en_pure (α := Entry) h) fun _ h _ => h
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact en_mono (en_el y) fun _ e h => (hy (h y e)).elim

  let Diagram (S : Set (Entry)) : Prop :=
    ∀ M, Ob S M → Acts S M ∧ ∀ N, Ob S N → MapData S M N ∧
      ∀ f : M ⟶ N, Ar S f → ImageData S f ∧
        ∀ L, Ob S L → ∀ g : N ⟶ L, Ar S g → ExactData S f g

  have diagram : Enforce (Diagram) := by
    unfold Diagram
    exact objectBind fun M => en_and (acts M) (objectBind fun N => en_and (maps M N)
      (arrowBind fun f => en_and (imageData f) (objectBind fun _ => arrowBind fun g => exactData f g)))
  let Link {K : Type} [CommRing K] [IsNoetherianRing K] (S : Set Entry) (κ : K →+* R) (A : FGModuleCat.{0} K) (X : FGModuleCat.{u} R) :=
    {f : A →ₛₗ[κ] X // Ob S X ∧ Function.Injective f ∧ ∀ x, El S X x ↔ ∃ a, f a = x}
  have linkEl {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {A : FGModuleCat.{0} K} (a : Link S κ A X) (x : A) : El S X (a.1 x) := (a.2.2.2 _).mpr ⟨x,rfl⟩
  have linkSmall {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (hx : Ob S X) : ∃ A, Nonempty (Link S κ A X) := by
    classical
    obtain ⟨h0,hac,n,x,hxg,hxs,hxr⟩ := (hd X hx).1
    letI : Module K X := Module.compHom X κ
    let g := Fintype.linearCombination K x
    have hr (z : X) : El S X z ↔ z ∈ LinearMap.range g := by
      constructor
      · intro hz
        obtain ⟨c,hc,hc'⟩ := hxr z hz
        choose b hb using fun i => (heq _).mp (hc i)
        refine ⟨b,?_⟩
        change (∑ i, κ (b i) • x i) = z
        simp only [hb,hc']
      · rintro ⟨b,rfl⟩
        change El S X (∑ i, κ (b i) • x i)
        exact Finset.sum_induction _ _ (fun y z hy hz => (hac y hy).2.1 z hz) h0
          (fun i _ => (hac _ (hxs i)).2.2 _ ((heq _).mpr ⟨_,rfl⟩))
    let M := (Fin n → K) ⧸ LinearMap.ker g
    let A := FGModuleCat.of K M
    let e : M ≃ₗ[K] LinearMap.range g := g.quotKerEquivRange
    let f : A →ₛₗ[κ] X := { toFun := fun a => (e a).1
                            map_add' := fun x y => congrArg Subtype.val (e.map_add x y)
                            map_smul' := fun c a => congrArg Subtype.val (e.map_smul c a) }
    refine ⟨A,⟨f,hx,Subtype.val_injective.comp e.injective,?_⟩⟩
    intro z
    rw [hr]
    constructor
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨a,rfl⟩
      exact (e a).property

  have generators {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {A : FGModuleCat.{0} K} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (a : Link S κ A X) :
      ∃ (n : ℕ) (x : Fin n → A), Submodule.span R (Set.range (a.1 ∘ x)) = ⊤ ∧
        Submodule.span K (Set.range x) = ⊤ := by
    obtain ⟨n,v,hv,hv',hv''⟩ := (hd X a.2.1).1.2.2
    choose x hx using fun i => (a.2.2.2 _).mp (hv' i)
    refine ⟨n,x,by simpa only [Function.comp_def,hx] using hv,?_⟩
    apply top_unique
    intro m _
    obtain ⟨c,hc,hc'⟩ := hv'' _ (linkEl a m)
    choose b hb using fun i => (heq _).mp (hc i)
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b,a.2.2.1 ?_⟩
    rw [map_sum]
    simpa only [LinearMap.map_smulₛₗ,hb,hx] using hc'

  let Correspond {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (a : Link S κ A X) (b : Link S κ B Y) (u : A ⟶ B) (f : X ⟶ Y) : Prop :=
    Ar S f ∧ ∀ m, b.1 (u m) = f (a.1 m)

  have liftArrow {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (a : Link S κ A X) (b : Link S κ B Y) (u : A ⟶ B) :
      ∃ f, Correspond a b u f := by
    obtain ⟨n,x,hx,hx'⟩ := generators hd heq a
    have hm := (hd X a.2.1).2 Y b.2.1
    have hrel (c : Fin n → R) (hc : ∀ i, Sc S (c i))
        (hz : ∑ i, c i • (a.1 ∘ x) i = 0) :
        ∑ i, c i • b.1 (u (x i)) = 0 := by
      choose d h using fun i => (heq _).mp (hc i)
      have hz' : ∑ i, d i • x i = 0 := by
        apply a.2.2.1
        simpa only [map_sum,map_zero,LinearMap.map_smulₛₗ,h,Function.comp_def] using hz
      have he' := congrArg (fun z => b.1 (u z)) hz'
      simpa only [map_sum,map_zero,LinearMap.map_smul,LinearMap.map_smulₛₗ,h,
        RingHom.id_apply] using he'
    obtain ⟨f,hf,hf'⟩ := hm.1 _ _ (fun i => linkEl a (x i)) _ (fun i => linkEl b (u (x i))) hx hrel
    refine ⟨f,hf,fun m => ?_⟩
    obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (show m ∈ Submodule.span K (Set.range x) by rw [hx']; trivial)
    simp only [Function.comp_apply] at hf'
    change b.1 (u.hom.hom _) = f.hom.hom (a.1 _)
    simp only [map_sum,LinearMap.map_smul,LinearMap.map_smulₛₗ]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hf' i).symm

  have dropArrow {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (hd : Diagram S) (a : Link S κ A X) (b : Link S κ B Y) {f : X ⟶ Y} (hf : Ar S f) :
      ∃ u, Correspond a b u f := by
    have him := ((hd X a.2.1).2 Y b.2.1).2 f hf
    choose u hu using fun m => (b.2.2.2 _).mp (him.1.1 _ (linkEl a m))
    change ∀ m, b.1 (u m) = f.hom.hom (a.1 m) at hu
    let v : A →ₗ[K] B :=
      { toFun := u
        map_add' := by intro x y; apply b.2.2.1; simp only [hu,map_add]
        map_smul' := by
          intro c x
          apply b.2.2.1
          simp only [hu,LinearMap.map_smulₛₗ,LinearMap.map_smul,RingHom.id_apply] }
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom v),hf,hu⟩

  have extLink {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A : FGModuleCat.{0} K} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (a : Link S κ A X) {f g : X ⟶ Y} (h : ∀ m, f (a.1 m) = g (a.1 m)) :
      f = g := by
    obtain ⟨n,x,hx,_⟩ := generators hd heq a
    ext z
    obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show z ∈ Submodule.span R (Set.range (a.1 ∘ x)) by rw [hx]; trivial)
    change f.hom.hom _ = g.hom.hom _
    simp only [map_sum,LinearMap.map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (h _)
  have match_null {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} {a : Link S κ A X} {b : Link S κ B Y} {u : A ⟶ B} {f : X ⟶ Y} (hf : Correspond a b u f) (x : A) :
      u x = 0 ↔ f (a.1 x) = 0 := by
    rw [← hf.2,← map_zero b.1,b.2.2.1.eq_iff]

  have match_im {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} {a : Link S κ A X} {b : Link S κ B Y} {u : A ⟶ B} {f : X ⟶ Y} (hd : Diagram S) (hf : Correspond a b u f) (y : B) :
      (∃ x, u x = y) ↔ ∃ x, f x = b.1 y := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hf.2 x).symm⟩
    · intro h
      obtain ⟨x,hx,he⟩ := (((hd X a.2.1).2 Y b.2.1).2 f hf.1).1.2.1 _ (linkEl b y) h
      obtain ⟨m,rfl⟩ := (a.2.2.2 x).mp hx
      exact ⟨m,b.2.2.1 ((hf.2 m).trans he)⟩

  have match_exact {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} {a : Link S κ A X} {b : Link S κ B Y} {u : A ⟶ B} {f : X ⟶ Y} {Z : FGModuleCat.{u} R} {C : FGModuleCat.{0} K} {c : Link S κ C Z} {v : B ⟶ C} {g : Y ⟶ Z} (hd : Diagram S) (hf : Correspond a b u f) (hg : Correspond b c v g) :
      Function.Exact u v ↔ Function.Exact f g := by
    constructor
    · intro h
      apply (((hd X a.2.1).2 Y b.2.1).2 f hf.1).2 Z c.2.1 g hg.1
      intro y hy
      obtain ⟨m,rfl⟩ := (b.2.2.2 _).mp hy
      rw [← match_null hg m,← match_im hd hf m]
      exact h m
    · intro h y
      change v y = 0 ↔ ∃ x, u x = y
      rw [match_null hg y,match_im hd hf y]
      exact h _

  have match_surj {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} {a : Link S κ A X} {b : Link S κ B Y} {u : A ⟶ B} {f : X ⟶ Y} (hd : Diagram S) (hf : Correspond a b u f) :
      Function.Surjective u ↔ Function.Surjective f := by
    constructor
    · intro h
      apply (((hd X a.2.1).2 Y b.2.1).2 f hf.1).1.2.2.2
      intro y hy
      obtain ⟨m,rfl⟩ := (b.2.2.2 _).mp hy
      exact (match_im hd hf m).mp (h _)
    · exact fun h y => (match_im hd hf y).mpr (h _)

  have match_inj {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} {a : Link S κ A X} {b : Link S κ B Y} {u : A ⟶ B} {f : X ⟶ Y} (hd : Diagram S) (hf : Correspond a b u f) :
      Function.Injective u ↔ Function.Injective f := by
    constructor
    · intro h
      apply (injective_iff_map_eq_zero f.hom.hom).mpr
      apply (((hd X a.2.1).2 Y b.2.1).2 f hf.1).1.2.2.1
      intro x hx h0
      obtain ⟨m,rfl⟩ := (a.2.2.2 _).mp hx
      have he : m = 0 := h (((match_null hf m).mpr h0).trans (map_zero u.hom.hom).symm)
      rw [he,map_zero]
    · intro h x y hxy
      apply a.2.2.1
      apply h
      rw [← hf.2,← hf.2,hxy]

  let FreeData (S : Set (Entry)) : Prop :=
    ∀ n, Ob S ((FGModuleCat.of R (Fin n → R))) ∧ ∀ x : Fin n → R, El S ((FGModuleCat.of R (Fin n → R))) x ↔ ∀ i, Sc S (x i)

  have freeData : Enforce (FreeData) := by
    unfold FreeData
    refine en_all fun n => en_and (en_ob _) ?_
    have h₁ : Enforce (fun S => ∀ x : Fin n → R, El S ((FGModuleCat.of R (Fin n → R))) x → ∀ i, Sc S (x i)) :=
      elementBind (M := (FGModuleCat.of R (Fin n → R))) fun x => en_all fun _ => en_sc _
    have h₂ : Enforce (fun S => ∀ x : Fin n → R, (∀ i, Sc S (x i)) → El S ((FGModuleCat.of R (Fin n → R))) x) :=
      en_tuple (α := Entry) Sum.inl Sum.inl_injective fun x => en_el (M := (FGModuleCat.of R (Fin n → R))) x
    exact en_mono (en_and h₁ h₂) fun S h x => ⟨h.1 x,h.2 x⟩

  let freeLink {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} (hfr : FreeData S) (hi : Function.Injective κ)
      (he : ∀ r, Sc S r ↔ ∃ x, κ x = r) (n : ℕ) : Link S κ ((FGModuleCat.of K (Fin n → K))) ((FGModuleCat.of R (Fin n → R))) := by
    let f : ((FGModuleCat.of K (Fin n → K))) →ₛₗ[κ] ((FGModuleCat.of R (Fin n → R))) :=
      { toFun := fun x => fun i => κ (x i)
        map_add' := by intro x y; funext i; exact map_add κ _ _
        map_smul' := by intro c x; funext i; exact map_mul κ _ _ }
    refine ⟨f,(hfr n).1,fun _ _ h => funext fun i => hi (congrFun h i),?_⟩
    ·
      intro x
      rw [(hfr n).2]
      constructor
      · intro hx
        choose y hy using fun i => (he _).mp (hx i)
        exact ⟨y,funext hy⟩
      · rintro ⟨y,rfl⟩ i
        exact (he _).mpr ⟨y i,rfl⟩

  let CokData (S : Set (Entry)) : Prop :=
    ∀ m n (f : (FGModuleCat.of R (Fin m → R)) ⟶ (FGModuleCat.of R (Fin n → R))), Ar S f →
      ∃ (Z : FGModuleCat.{u} R) (_ : Ob S Z) (g : (FGModuleCat.of R (Fin n → R)) ⟶ Z),
        Ar S g ∧ Function.Exact f g ∧ Function.Surjective g

  have cokData : Enforce (CokData) := by
    unfold CokData
    refine en_all fun m => en_all fun n => arrowBind ?_
    intro f
    let V := LinearMap.range f.hom.hom
    let Z := FGModuleCat.of R ((Fin n → R) ⧸ V)
    let g : (FGModuleCat.of R (Fin n → R)) ⟶ Z := ObjectProperty.homMk (ModuleCat.ofHom V.mkQ)
    apply en_mono (en_and (en_ob Z) (en_ar g))
    intro _ h
    exact ⟨Z,h.1,g,h.2,fun y => Submodule.Quotient.mk_eq_zero V, V.mkQ_surjective⟩

  let linkPull {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (b : Link S κ B Y) (e : A ≃ₗ[K] B) : Link S κ A Y := by
    let f : A →ₛₗ[κ] Y :=
      { toFun := fun x => b.1 (e x)
        map_add' := by intro x y; simp only [map_add]
        map_smul' := by intro c x; simp only [map_smul,LinearMap.map_smulₛₗ] }
    refine ⟨f,b.2.1,b.2.2.1.comp e.injective,?_⟩
    ·
      intro y
      rw [b.2.2.2]
      exact ⟨fun ⟨x,hx⟩ => ⟨e.symm x,by change b.1 (e (e.symm x)) = _; rw [e.apply_symm_apply,hx]⟩,
        fun ⟨x,hx⟩ => ⟨e x,hx⟩⟩

  have linkLarge {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) [IsLocalRing K] (hi : Function.Injective κ) (hfr : FreeData S) (hc : CokData S)
      (A : FGModuleCat.{0} K) : ∃ X, Nonempty (Link S κ A X) := by
    obtain ⟨m,n,u,v,he,hv⟩ := fgPresent A
    let d := freeLink hfr hi heq m
    let e := freeLink hfr hi heq n
    obtain ⟨f,hf⟩ := liftArrow hd heq d e u
    obtain ⟨Z,hZ,g,hg,hfg,hsg⟩ := hc m n f hf.1
    obtain ⟨C,⟨l⟩⟩ := linkSmall hd heq hZ
    obtain ⟨w,hw⟩ := dropArrow hd e l hg
    have hw' := (match_surj hd hw).mpr hsg
    have he' := (match_exact hd hf hw).mpr hfg
    have hk : LinearMap.ker v.hom.hom = LinearMap.ker w.hom.hom := by
      ext y
      exact (he y).trans (he' y).symm
    let t : A ≃ₗ[K] C := (v.hom.hom.quotKerEquivOfSurjective hv).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (w.hom.hom.quotKerEquivOfSurjective hw'))
    exact ⟨Z,⟨linkPull l t⟩⟩

  let ProjData (S : Set (Entry)) : Prop :=
    ∀ M, Ob S M → Projective M → ∃ (n : ℕ) (r : Retract M ((FGModuleCat.of R (Fin n → R)))), Ar S r.i ∧ Ar S r.r

  have projData : Enforce (ProjData) := by
    unfold ProjData
    refine objectBind fun M => en_imp ?_
    intro hM
    obtain ⟨_,n,_,g,_,hg⟩ := fgPresent M
    have := epiOfSurj g hg
    let t : Retract M ((FGModuleCat.of R (Fin n → R))) := ⟨Projective.factorThru (𝟙 M) g,g,by simp⟩
    exact en_mono (en_and (en_ar t.i) (en_ar t.r)) fun _ h => ⟨n,t,h⟩

  have downRetr {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (a : Link S κ A X) (b : Link S κ B Y) (r : Retract X Y)
      (hi : Ar S r.i) (hr : Ar S r.r) (d : Diagram S) : Nonempty (Retract A B) := by
    obtain ⟨u,hu⟩ := dropArrow d a b hi
    obtain ⟨v,hv⟩ := dropArrow d b a hr
    refine ⟨u,v,?_⟩
    ext x
    apply a.2.2.1
    change a.1 (v (u x)) = a.1 x
    rw [hv.2,hu.2]
    exact ConcreteCategory.congr_hom r.retract _

  have upRetr {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B : FGModuleCat.{0} K} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (a : Link S κ A X) (b : Link S κ B Y) (r : Retract A B) : Nonempty (Retract X Y) := by
    obtain ⟨u,hu⟩ := liftArrow hd heq a b r.i
    obtain ⟨v,hv⟩ := liftArrow hd heq b a r.r
    refine ⟨u,v,?_⟩
    apply extLink hd heq a
    intro x
    change v (u (a.1 x)) = a.1 x
    rw [← hu.2,← hv.2]
    exact congrArg a.1 (ConcreteCategory.congr_hom r.retract x)

  have linkProj {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {A : FGModuleCat.{0} K} (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r)  (hi : Function.Injective κ) (hfr : FreeData S) (hpr : ProjData S) [IsLocalRing K] (a : Link S κ A X) : Projective A ↔ Projective X := by
    constructor
    · intro hA
      obtain ⟨_,n,_,g,_,hg⟩ := fgPresent A
      have := epiOfSurj g hg
      let t : Retract A ((FGModuleCat.of K (Fin n → K))) := ⟨Projective.factorThru (𝟙 A) g,g,by simp⟩
      exact projRetr (upRetr hd heq a (freeLink hfr hi heq n) t).some (freeProjective _)
    · intro hx
      obtain ⟨n,r,hi',hr⟩ := hpr X a.2.1 hx
      exact projRetr (downRetr a (freeLink hfr hi heq n) r hi' hr hd).some (freeProjective _)

  have dropSES {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y Z : FGModuleCat.{u} R} {A B C : FGModuleCat.{0} K} [IsLocalRing K] (hd : Diagram S) (a : Link S κ A X) (b : Link S κ B Y) (c : Link S κ C Z)
      {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Ar S f) (hg : Ar S g)
      (h : ∃ w, (ShortComplex.mk f g w).ShortExact) :
      ∃ (u : A ⟶ B) (v : B ⟶ C) (w : u ≫ v = 0), (ShortComplex.mk u v w).ShortExact := by
    obtain ⟨u,hu⟩ := dropArrow hd a b hf
    obtain ⟨v,hv⟩ := dropArrow hd b c hg
    obtain ⟨h₁,h₂,h₃⟩ := (fgPair f g).mp h
    exact ⟨u,v,(fgPair u v).mpr ⟨(match_inj hd hu).mpr h₁,(match_surj hd hv).mpr h₂,(match_exact hd hu hv).mpr h₃⟩⟩

  have liftSES {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y Z : FGModuleCat.{u} R} {A B C : FGModuleCat.{0} K} [IsLocalRing K] (hd : Diagram S) (heq : ∀ r, Sc S r ↔ ∃ x, κ x = r) (a : Link S κ A X) (b : Link S κ B Y) (c : Link S κ C Z)
      {u : A ⟶ B} {v : B ⟶ C} (h : ∃ w, (ShortComplex.mk u v w).ShortExact) :
      ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
    obtain ⟨f,hf⟩ := liftArrow hd heq a b u
    obtain ⟨g,hg⟩ := liftArrow hd heq b c v
    obtain ⟨h₁,h₂,h₃⟩ := (fgPair u v).mp h
    exact ⟨f,g,(fgPair f g).mpr ⟨(match_inj hd hf).mp h₁,(match_surj hd hg).mp h₂,(match_exact hd hf hg).mp h₃⟩⟩

  have downSum {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X Y : FGModuleCat.{u} R} {A B C : FGModuleCat.{0} K} (a : Link S κ A X) (b : Link S κ B Y) (c : Link S κ C (X ⊞ Y))
      (hf : Ar S (biprod.fst : X ⊞ Y ⟶ X)) (hg : Ar S (biprod.snd : X ⊞ Y ⟶ Y))
      (hi : Ar S (biprod.inl : X ⟶ X ⊞ Y)) (hj : Ar S (biprod.inr : Y ⟶ X ⊞ Y))
      (d : Diagram S) : Nonempty (Retract C (A ⊞ B)) := by
    obtain ⟨f,u⟩ := dropArrow d c a hf
    obtain ⟨g,v⟩ := dropArrow d c b hg
    obtain ⟨i,p⟩ := dropArrow d a c hi
    obtain ⟨j,q⟩ := dropArrow d b c hj
    refine ⟨biprod.lift f g,biprod.desc i j,?_⟩
    rw [biprod.lift_desc]
    ext x
    apply c.2.2.1
    change c.1 (i (f x) + j (g x)) = c.1 x
    rw [map_add,p.2,q.2,u.2,v.2]
    exact ConcreteCategory.congr_hom (biprod.total (X := X) (Y := Y)) _

  let Frame {K : Type} [CommRing K] [IsNoetherianRing K] (S : Set (Entry)) (κ : K →+* R) : Prop :=
    Diagram S ∧ Function.Injective κ ∧ (∀ r, Sc S r ↔ ∃ x, κ x = r) ∧
    FreeData S ∧ ProjData S ∧ CokData S

  let Test {K : Type} [CommRing K] [IsNoetherianRing K] (S : Set (Entry)) (κ : K →+* R)
      (B : Option ℕ → ObjectProperty (FGModuleCat.{0} K)) : Prop :=
    Frame S κ ∧ (∀ j, (B j).IsStableUnderRetracts) ∧
    (∀ M, Link S κ M A → B (some 0) M) ∧
    (∀ j X, Projective X → B (some j) X) ∧
    (∀ j X Y, B (some j) X → B (some j) Y → B (some j) (X ⊞ Y)) ∧
    (∀ Q : ShortComplex (FGModuleCat.{0} K), Q.ShortExact →
      (Projective Q.X₂ → B (some 0) Q.X₃ → B (some 0) Q.X₁) ∧
      (∀ j, B (some j) Q.X₁ → B (some 0) Q.X₃ → B (some (j+1)) Q.X₂) ∧
      (Projective Q.X₂ → B none Q.X₁ → B none Q.X₃)) ∧
    B (some n) ≤ B none
  let passes (j : Option ℕ) (X : FGModuleCat.{u} R) (S : Set (Entry)) : Prop :=
    ∀ (K : Type) [CommRing K] [IsLocalRing K] [IsNoetherianRing K]
      (κ : K →+* R) (B : Option ℕ → ObjectProperty (FGModuleCat.{0} K)),
        Test S κ B → ∀ M, Link S κ M X → B j M

  let possible (j : Option ℕ) : ObjectProperty (FGModuleCat.{u} R) := fun X => Enforce (passes j X)

  have passRet (j : Option ℕ) : (possible j).IsStableUnderRetracts := by
    constructor
    intro X Y r h
    change Enforce (passes j Y) at h
    apply en_mono (en_and h (en_and (en_ob Y) (en_and (en_ar r.i) (en_ar r.r))))
    rintro S ⟨hy,hY,hi,hr⟩ K _ _ _ κ B t M m
    obtain ⟨N,⟨l⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hY
    have := t.2.1 j
    exact (B j).prop_of_retract (downRetr m l r hi hr t.1.1).some (hy K κ B t N l)

  have passProj (j : ℕ) (X : FGModuleCat.{u} R) (hx : Projective X) :
      possible (some j) X := by
    apply en_mono (en_ob X)
    intro S _ K _ _ _ κ B t M m
    exact t.2.2.2.1 j M ((linkProj t.1.1 t.1.2.2.1 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2.1 m).mpr hx)

  have passSum (j : ℕ) (X Y : FGModuleCat.{u} R)
      (hx : possible (some j) X) (hy : possible (some j) Y) :
      possible (some j) (X ⊞ Y) := by
    unfold possible at *
    have h := en_and (en_and (en_and hx hy) (en_and (en_ob X) (en_ob Y)))
      (en_and (en_and (en_ar (biprod.fst : X ⊞ Y ⟶ X)) (en_ar (biprod.snd : X ⊞ Y ⟶ Y)))
        (en_and (en_ar (biprod.inl : X ⟶ X ⊞ Y)) (en_ar (biprod.inr : Y ⟶ X ⊞ Y))))
    apply en_mono h
    rintro S ⟨⟨⟨hx,hy⟩,hX,hY⟩,⟨hf,hg⟩,hi,hj⟩ K _ _ _ κ B t M m
    obtain ⟨U,⟨u⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hX
    obtain ⟨V,⟨v⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hY
    have := t.2.1 (some j)
    exact (B (some j)).prop_of_retract (downSum u v m hf hg hi hj t.1.1).some
      (t.2.2.2.2.1 j U V (hx K κ B t U u) (hy K κ B t V v))

  have passSES (Q : ShortComplex (FGModuleCat.{u} R)) (hQ : Q.ShortExact) :
      (Projective Q.X₂ → possible (some 0) Q.X₃ → possible (some 0) Q.X₁) ∧
      (∀ j, possible (some j) Q.X₁ → possible (some 0) Q.X₃ →
        possible (some (j+1)) Q.X₂) ∧
      (Projective Q.X₂ → possible none Q.X₁ → possible none Q.X₃) := by
    have d := en_and (en_and (en_and (en_ob Q.X₁) (en_ob Q.X₂)) (en_ob Q.X₃))
      (en_and (en_ar Q.f) (en_ar Q.g))
    unfold possible
    refine ⟨?_,?_,?_⟩
    · intro hp hx
      apply en_mono (en_and hx d)
      rintro S ⟨h,⟨⟨_,hy⟩,hz⟩,hf,hg⟩ K _ _ _ κ B t M m
      obtain ⟨Y,⟨y⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hy
      obtain ⟨Z,⟨z⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hz
      obtain ⟨f,g,w,hs⟩ := dropSES t.1.1 m y z hf hg ⟨Q.zero,hQ⟩
      exact (t.2.2.2.2.2.1 _ hs).1 ((linkProj t.1.1 t.1.2.2.1 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2.1 y).mpr hp) (h K κ B t Z z)
    · intro j hx hy
      apply en_mono (en_and (en_and hx hy) d)
      rintro S ⟨⟨h,h'⟩,⟨⟨hx,_⟩,hz⟩,hf,hg⟩ K _ _ _ κ B t M m
      obtain ⟨X,⟨x⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hx
      obtain ⟨Z,⟨z⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hz
      obtain ⟨f,g,w,hs⟩ := dropSES t.1.1 x m z hf hg ⟨Q.zero,hQ⟩
      exact (t.2.2.2.2.2.1 _ hs).2.1 j (h K κ B t X x) (h' K κ B t Z z)
    · intro hp hx
      apply en_mono (en_and hx d)
      rintro S ⟨h,⟨⟨hx,hy⟩,_⟩,hf,hg⟩ K _ _ _ κ B t M m
      obtain ⟨X,⟨x⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hx
      obtain ⟨Y,⟨y⟩⟩ := linkSmall t.1.1 t.1.2.2.1 hy
      obtain ⟨f,g,w,hs⟩ := dropSES t.1.1 x y m hf hg ⟨Q.zero,hQ⟩
      exact (t.2.2.2.2.2.1 _ hs).2.2 ((linkProj t.1.1 t.1.2.2.1 t.1.2.1 t.1.2.2.2.1 t.1.2.2.2.2.1 y).mpr hp) (h K κ B t X x)

  have passBound (P : ObjectProperty (FGModuleCat.{u} R)) (h : boundedBy P A n) :
      Enforce (fun S => ∀ X, Ob S X → P X → passes none X S) := by
    have hA : possible (some 0) A := by
      apply en_mono (en_ob A)
      intro S _ K _ _ _ κ B t M m
      exact t.2.2.1 M m
    have ht : possible (some n) ≤ possible none := by
      intro X hx
      unfold possible at *
      apply en_mono hx
      intro S h K _ _ _ κ B t M m
      exact t.2.2.2.2.2.2 M (h K κ B t M m)
    have := passRet none
    have h' := h (fun j => possible (some j)) (possible none)
      (fun j => passRet (some j)) inferInstance hA (passProj) (passSum) (passSES) ht
    exact objectBind fun X => en_imp (h' X)
  let restrictP {K : Type} [CommRing K] [IsNoetherianRing K] (S : Set (Entry)) (κ : K →+* R) (P : ObjectProperty (FGModuleCat.{u} R)) :
      ObjectProperty (FGModuleCat.{0} K) :=
    fun M => ∃ X, Nonempty (Link S κ M X) ∧ P X

  have linkTest {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {M : FGModuleCat.{0} K} [IsLocalRing K] (fr : Frame S κ) {P : ObjectProperty (FGModuleCat.{u} R)} (hp : P.IsStableUnderRetracts) (m : Link S κ M X) :
      restrictP S κ P M ↔ P X := by
    refine ⟨?_,fun h => ⟨X,⟨m⟩,h⟩⟩
    rintro ⟨Y,⟨y⟩,hy⟩
    exact P.prop_of_retract (upRetr fr.1 fr.2.2.1 m y (Retract.refl _)).some hy

  have restrictResolving {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} [IsLocalRing K] (fr : Frame S κ) {P : ObjectProperty (FGModuleCat.{u} R)} (hp : resolving P) : resolvingSmall (restrictP S κ P) := by
    have := hp.1
    refine ⟨⟨?_⟩,?_,?_⟩
    · intro M N r hN
      obtain ⟨X,⟨x⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 M
      obtain ⟨Y,⟨y⟩,hy⟩ := hN
      exact ⟨X,⟨x⟩,P.prop_of_retract (upRetr fr.1 fr.2.2.1 x y r).some hy⟩
    · intro M hm
      obtain ⟨X,⟨x⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 M
      exact ⟨X,⟨x⟩,hp.2.1 _ ((linkProj fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.1 x).mp hm)⟩
    · intro Q hQ
      obtain ⟨X,⟨x⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 Q.X₁
      obtain ⟨Y,⟨y⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 Q.X₂
      obtain ⟨Z,⟨z⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 Q.X₃
      obtain ⟨f,g,h,he⟩ := liftSES fr.1 fr.2.2.1 x y z (u := Q.f) (v := Q.g) ⟨Q.zero,hQ⟩
      rw [linkTest fr hp.1 x,linkTest fr hp.1 y,linkTest fr hp.1 z]
      exact hp.2.2 _ he

  have restrictAvoid {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {M : FGModuleCat.{0} K} [IsLocalRing K] (fr : Frame S κ) {P : ObjectProperty (FGModuleCat.{u} R)} {I : Ideal R} (hx : avoidsModule I X P) (a : Link S κ M X) :
      avoidsModuleSmall (I.comap κ) M (restrictP S κ P) := by
    rintro r hr N ⟨Y,⟨b⟩,hY⟩ u v he
    obtain ⟨f,hf⟩ := liftArrow fr.1 fr.2.2.1 a b u
    obtain ⟨g,hg⟩ := liftArrow fr.1 fr.2.2.1 b a v
    apply hx (κ r) hr Y hY f g
    apply extLink fr.1 fr.2.2.1 a
    intro m
    change κ r • a.1 m = g (f (a.1 m))
    rw [← hf.2,← hg.2,← LinearMap.map_smulₛₗ]
    exact congrArg a.1 (ConcreteCategory.congr_hom he m)

  have restrictPersist {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {X : FGModuleCat.{u} R} {M : FGModuleCat.{0} K} [IsLocalRing K] (fr : Frame S κ) {P : ObjectProperty (FGModuleCat.{u} R)} {I : Ideal R} (hx : persist I X P) (a : Link S κ M X) :
      persistSmall (I.comap κ) M (restrictP S κ P) := by
    obtain ⟨W,hW,hs,ht⟩ := hx
    refine ⟨restrictP S κ W,⟨X,⟨a⟩,hW⟩,?_,?_⟩
    · rintro Q hQ hp ⟨Z,⟨z⟩,hz⟩
      obtain ⟨X,⟨x⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 Q.X₁
      obtain ⟨Y,⟨y⟩⟩ := linkLarge fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.2 Q.X₂
      obtain ⟨f,g,h,he⟩ := liftSES fr.1 fr.2.2.1 x y z (u := Q.f) (v := Q.g) ⟨Q.zero,hQ⟩
      exact ⟨X,⟨x⟩,hs _ he ((linkProj fr.1 fr.2.2.1 fr.2.1 fr.2.2.2.1 fr.2.2.2.2.1 y).mp hp) hz⟩
    · rintro N ⟨Y,⟨b⟩,hy⟩
      exact restrictAvoid fr (ht Y hy) b

  have restrictBound {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} {M : FGModuleCat.{0} K} [IsLocalRing K] (fr : Frame S κ) {P : ObjectProperty (FGModuleCat.{u} R)} (hid : Ar S (𝟙 A)) (hp : ∀ X, Ob S X → P X → passes none X S) (l : Link S κ M A)
      (B : ℕ → ObjectProperty (FGModuleCat.{0} K)) (U : ObjectProperty (FGModuleCat.{0} K))
      (hr : ∀ j, (B j).IsStableUnderRetracts) (hu : U.IsStableUnderRetracts)
      (ha : B 0 M) (hproj : ∀ j X, Projective X → B j X)
      (hsum : ∀ j X Y, B j X → B j Y → B j (X ⊞ Y))
      (hs : ∀ Q : ShortComplex (FGModuleCat.{0} K), Q.ShortExact →
        (Projective Q.X₂ → B 0 Q.X₃ → B 0 Q.X₁) ∧
        (∀ j, B j Q.X₁ → B 0 Q.X₃ → B (j+1) Q.X₂) ∧
        (Projective Q.X₂ → U Q.X₁ → U Q.X₃))
      (hle : B n ≤ U) : restrictP S κ P ≤ U := by
    let B' : Option ℕ → ObjectProperty (FGModuleCat.{0} K) := fun j => j.elim U B
    have t : Test S κ B' := by
      refine ⟨fr,?_,?_,hproj,hsum,hs,hle⟩
      · rintro (_|j)
        · exact hu
        · exact hr j
      · intro N m
        exact (B 0).prop_of_retract (downRetr m l ⟨𝟙 A,𝟙 A,by simp⟩ hid hid fr.1).some ha
    rintro N ⟨X,⟨x⟩,hX⟩
    exact hp X x.2.1 hX K κ B' t N x

  let CyclicData (I : Ideal R) (S : Set (Entry)) : Prop :=
    Ob S (FGModuleCat.of R (R ⧸ I)) ∧
      ∀ y, El S (FGModuleCat.of R (R ⧸ I)) y ↔ ∃ x, Sc S x ∧ Ideal.Quotient.mk I x = y

  have cyclicData (I : Ideal R) : Enforce (CyclicData I) := by
    let M := FGModuleCat.of R (R ⧸ I)
    have h₁ : Enforce (fun S => ∀ y, El S M y → ∃ x, Sc S x ∧ Ideal.Quotient.mk I x = y) := by
      apply elementBind
      intro y
      obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (I := I) y
      exact en_mono (en_sc x) fun _ h => ⟨x,h,hx⟩
    have h₂ : Enforce (fun S => ∀ x, Sc S x → El S M (Ideal.Quotient.mk I x)) :=
      scalarBind fun x => en_el (M := M) _
    apply en_mono (en_and (en_ob M) (en_and h₁ h₂))
    rintro S ⟨ho,h,k⟩
    refine ⟨ho,fun y => ⟨h y,?_⟩⟩
    rintro ⟨x,hx,rfl⟩
    exact k x hx

  have linkCyclic {S : Set (Entry)} {K : Type} [CommRing K] [IsNoetherianRing K] {κ : K →+* R} [IsLocalRing K] (fr : Frame S κ) (I : Ideal R) (hc : CyclicData I S) :
      Nonempty (Link S κ (FGModuleCat.of K (K ⧸ I.comap κ)) (FGModuleCat.of R (R ⧸ I))) := by
    let L := I.comap κ
    let g := Ideal.Quotient.lift L ((Ideal.Quotient.mk I).comp κ)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hg (x : K) : g (Ideal.Quotient.mk L x) = Ideal.Quotient.mk I (κ x) := rfl
    have hi : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).mpr
      intro y hy
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (show κ x ∈ I from
        Ideal.Quotient.eq_zero_iff_mem.mp ((hg x).symm.trans hy))
    let f : (K ⧸ L) →ₛₗ[κ] (R ⧸ I) :=
      { toFun := g
        map_add' := map_add g
        map_smul' := by
          intro a x
          change g (Ideal.Quotient.mk L a * x) = Ideal.Quotient.mk I (κ a) * g x
          rw [map_mul,hg] }
    refine ⟨f,hc.1,hi,?_⟩
    intro y
    rw [hc.2]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨x,rfl⟩ := (fr.2.2.1 _).mp hr
      exact ⟨Ideal.Quotient.mk L x,hg x⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := L) z
      exact ⟨κ x,(fr.2.2.1 _).mpr ⟨_,rfl⟩,(hg x).symm⟩
  have e := en_and (en_and (en_and (arith) diagram) (en_and (en_and freeData projData) cokData))
    (en_and (en_and (en_ob A) (en_ar (𝟙 A))) (en_and (cyclicData I) (passBound P hb)))
  obtain ⟨S,hS,⟨⟨⟨hs,hs'⟩,⟨hf,hpr⟩,hc⟩,⟨ho,hi⟩,hcy,hpas⟩⟩ := en_have_set e
  obtain ⟨K,hK,hl,hn,hct,κ,hin,he⟩ := smallRing hS hs
  have t : Frame S κ := ⟨hs',hin,he,hf,hpr,hc⟩
  obtain ⟨M,⟨m⟩⟩ := linkSmall hs' he ho
  exact ⟨K,hK,hn,hl,hct,M,I.comap κ,restrictP S κ P,restrictP S κ D,hI.comap κ,
    restrictResolving t hp,restrictResolving t hd,⟨A,⟨m⟩,hA⟩,restrictPersist t h₁ m,
    restrictPersist t h₂ (linkCyclic t I hcy).some,restrictBound t hi hpas m⟩

end Hull

open Generation Hull

/-- The localization assertion carries both exclusions to the closed point.
The extension bound pulls back along an exact functor preserving projectives. -/
lemma smallCase (h₁ : H1) (h₂ : H2)
    (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Countable R]
    (M : FGModuleCat.{0} R) (I : Ideal R) (P D : ObjectProperty (FGModuleCat.{0} R)) (n : ℕ) :
    let resolvingSmall {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C) : Prop :=
      P.IsStableUnderRetracts ∧ (∀ F, Projective F → P F) ∧
        ∀ S : ShortComplex C, S.ShortExact → (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₂ → P S.X₃ → P S.X₁)

    let avoidsModuleSmall {R : Type} [CommRing R] (I : Ideal R)
        (M : FGModuleCat.{0} R) (P : ObjectProperty (FGModuleCat.{0} R)) : Prop :=
      ∀ s : R, s ∉ I → ∀ Z, P Z → ∀ (a : M ⟶ Z) (b : Z ⟶ M), s • 𝟙 M ≠ a ≫ b


    let persistSmall {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
        (M : FGModuleCat.{0} R) (P : ObjectProperty (FGModuleCat.{0} R)) : Prop :=
      ∃ W : ObjectProperty (FGModuleCat.{0} R), W M ∧
        (∀ S : ShortComplex (FGModuleCat.{0} R), S.ShortExact → Projective S.X₂ → W S.X₃ → W S.X₁) ∧
        ∀ X, W X → avoidsModuleSmall I X P


    let limited {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C) (A : C) (n : ℕ) : Prop :=
      ∀ (B : ℕ → ObjectProperty C) (U : ObjectProperty C),
        (∀ j, (B j).IsStableUnderRetracts) → U.IsStableUnderRetracts →
        B 0 A → (∀ j X, Projective X → B j X) → (∀ j X Y, B j X → B j Y → B j (X ⊞ Y)) →
        (∀ S : ShortComplex C, S.ShortExact →
          (Projective S.X₂ → B 0 S.X₃ → B 0 S.X₁) ∧
          (∀ j, B j S.X₁ → B 0 S.X₃ → B (j+1) S.X₂) ∧
          (Projective S.X₂ → U S.X₁ → U S.X₃)) → B n ≤ U → P ≤ U
    I.IsPrime → resolvingSmall P → resolvingSmall D → P M →
    persistSmall I M D → persistSmall I (FGModuleCat.of R (R ⧸ I)) P →
    limited P M n → False := by
  intro resolvingSmall avoidsModuleSmall persistSmall limited hi hp hd hm hm' hc hb
  obtain ⟨K,_,_,_,_,F,hadd,hpr,hex,⟨e⟩,hl⟩ := h₂ R I
  obtain ⟨W,hw,hw₁,hw₂,hw₃,hw₄,hw₅⟩ := hl P hp.1 hp.2.1 hp.2.2
  obtain ⟨V,hv,hv₁,hv₂,_,_,hv₅⟩ := hl D hd.1 hd.2.1 hd.2.2
  have hnx : ¬ V (F.obj M) := by
    intro h
    obtain ⟨N,hN,hk,ha⟩ := hm'
    obtain ⟨Y,hy,s,hs,Z,hZ,a,b,he⟩ := hv₅ M N hN hk h
    exact ha Y hy s hs Z hZ a b he
  have hnc : ¬ W (FGModuleCat.of K (K ⧸ IsLocalRing.maximalIdeal K)) := by
    intro h
    obtain ⟨N,hN,hk,ha⟩ := hc
    obtain ⟨Y,hy,s,hs,Z,hZ,a,b,he⟩ := hw₅ _ N hN hk (W.prop_of_iso e.symm h)
    exact ha Y hy s hs Z hZ a b he
  obtain ⟨B,U,hr,hu,h0,hp',hsum,hs,hle,hbad⟩ := h₁ K (F.obj M) W V
    (by intro Q h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact ⟨hw,hw₁,hw₂⟩
        · exact ⟨hv,hv₁,hv₂⟩)
    (hw₃ M hm) hnx hnc n
  have hret (Q : ObjectProperty (FGModuleCat.{0} K)) (h : Q.IsStableUnderRetracts) :
      (Q.inverseImage F).IsStableUnderRetracts := by
    constructor
    intro X Y r hy
    exact Q.prop_of_retract ⟨F.map r.i,F.map r.r,
      by rw [← F.map_comp,r.retract,CategoryTheory.Functor.map_id]⟩ hy
  have H : P ≤ U.inverseImage F := by
    refine hb (fun j => (B j).inverseImage F) (U.inverseImage F)
      (fun j => hret _ (hr j)) (hret U hu) h0 (fun j X hx => hp' j _ (hpr X hx))
      ?_ ?_ (fun X hx => hle (F.obj X) hx)
    · intro j X Y hx hy
      have := preservesBinaryBiproducts_of_preservesBiproducts F
      exact (B j).prop_of_iso (F.mapBiprod X Y).symm (hsum j _ _ hx hy)
    · intro S h
      obtain ⟨h1,h2,h3⟩ := hs _ (hex S h)
      exact ⟨fun h => h1 (hpr _ h),h2,fun h => h3 (hpr _ h)⟩
  apply hbad
  exact hw₄ U hu H (fun S h => (hs S h).2.2)

theorem main : H1 → H2 → type_of% @OMA.S_singularity_category_strong_generation_conjecture.main := by
  intro h1 h2 R _ _ _ _ T _ _ hnz hgen
  by_contra ht
  obtain ⟨A,I,P,D,n,hI,hp,hd,ha,hx,hy,hb⟩ := moduleObstruction R T hnz hgen ht
  obtain ⟨K,_,_,_,_,M,J,Q,E,hJ,hQ,hE,hM,h1',h2',h3'⟩ :=
    Hull.extract A n hI hp hd ha hx hy hb
  exact smallCase h1 h2 K M J Q E n hJ hQ hE hM h1' h2' h3'

end OMA.R_singularity_category_strong_generation_conjecture_R1
