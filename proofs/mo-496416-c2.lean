import OMAStatements.S_mo_496416_c2
import Mathlib

/-!
Proof of mo-496416-c2. Source of the argument: for the obstruction, the remark of the commenter Z.M at
https://mathoverflow.net/questions/496416 (initial and final object of the slice differ); the
quasi-coherence of the pushforward, the calculus of fractions on slices and the rest are written here.

Outline. (1) If W has right calculus of fractions on C, so does its preimage on C_{/A}, and the functor
C_{/A} -> C[W^-1]_{/A} is a localization: roofs lift, and two parallel maps of the slice which agree in
C[W^-1] are equalized by a map of W. (2) A module on X is quasi-coherent as soon as its restrictions to
affine opens are tilde of a module; this gives stability under direct sums and the quasi-coherence of
i_* O_Y, since sections over basic opens of an affine open are localizations. (3) Bounded complexes form a
triangulated subcategory of K(QCoh X), and quasi-isomorphisms are the maps with acyclic cone, hence right
calculus of fractions. (4) In a preadditive slice there is a map from the final object to 0 : F -> F, so
the identity of F factors through 0; apply the zeroth cohomology sheaf in the derived case.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open OMA.S_mo_496416_c2

universe u v w w'

namespace MO496416

section
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (L : C ⥤ D) (W : MorphismProperty C)

instance sliceRight [W.HasRightCalculusOfFractions] (A : C) :
    (W.inverseImage (Over.forget A)).HasRightCalculusOfFractions where
  id_mem X := W.id_mem _
  comp_mem f g hf hg := W.comp_mem _ _ hf hg
  exists_rightFraction X Y φ := by
    obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
      (W := W) (MorphismProperty.LeftFraction.mk φ.f.left φ.s.left φ.hs)
    dsimp at hψ
    refine ⟨MorphismProperty.RightFraction.mk (X' := Over.mk (ψ.s ≫ X.hom))
      (Over.homMk ψ.s rfl) ψ.hs (Over.homMk ψ.f ?_), ?_⟩
    · have h1 := Over.w φ.f
      have h2 := Over.w φ.s
      dsimp at h1 h2 ⊢
      rw [← h2, ← Category.assoc, ← hψ, Category.assoc, h1]
    · ext
      exact hψ
  ext X Y Y' f₁ f₂ s hs h := by
    obtain ⟨X', t, ht, fac⟩ := MorphismProperty.HasRightCalculusOfFractions.ext (W := W)
      f₁.left f₂.left s.left hs (congrArg CommaMorphism.left h)
    exact ⟨Over.mk (t ≫ X.hom), Over.homMk t rfl, ht, by ext; exact fac⟩

theorem slice_isLocalization [W.HasRightCalculusOfFractions] [L.IsLocalization W] (A : C) :
    (Over.post (X := A) L).IsLocalization (W.inverseImage (Over.forget A)) := by
  set W' := W.inverseImage (Over.forget A) with hW'
  have hinv : W'.IsInvertedBy (Over.post (X := A) L) := by
    intro X Y f hf
    have : IsIso ((Over.forget _).map ((Over.post (X := A) L).map f)) :=
      Localization.inverts L W _ hf
    exact isIso_of_reflects_iso _ (Over.forget _)
  let Ψ := Localization.Construction.lift (Over.post (X := A) L) hinv
  have hΨ : W'.Q ⋙ Ψ = Over.post (X := A) L := Localization.Construction.fac _ _
  have hmap : ∀ {a b : Over A} (f : a ⟶ b),
      (Ψ.map (W'.Q.map f)).left = L.map f.left := by
    intro a b f
    have h := Functor.congr_hom hΨ f
    have h' : Ψ.map (W'.Q.map f) = (Over.post (X := A) L).map f := by
      refine h.trans ?_
      exact (Category.id_comp (X := (Over.post (X := A) L).obj a) _).trans
        (Category.comp_id (Y := (Over.post (X := A) L).obj b) _)
    rw [h']
    rfl
  have hroof : ∀ {a b : Over A} (φ : W'.Q.obj a ⟶ W'.Q.obj b),
      ∃ (c : Over A) (s : c ⟶ a) (_ : W' s) (f : c ⟶ b), W'.Q.map s ≫ φ = W'.Q.map f := by
    intro a b φ
    obtain ⟨z, hz⟩ := Localization.exists_rightFraction W'.Q W' φ
    exact ⟨z.X', z.s, z.hs, z.f, by rw [hz]; simp⟩
  have hfaith : Ψ.Faithful := by
    refine ⟨fun {a b} φ ψ h => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a', W'.Q.obj a' = a := ⟨_, Localization.Construction.objEquiv W' |>.right_inv a⟩
    obtain ⟨b, rfl⟩ : ∃ a', W'.Q.obj a' = b := ⟨_, Localization.Construction.objEquiv W' |>.right_inv b⟩
    obtain ⟨c, s, hs, f, hf⟩ := hroof φ
    obtain ⟨d, t, ht, g, hg⟩ := hroof (W'.Q.map s ≫ ψ)
    have h1 : W'.Q.map (t ≫ f) = W'.Q.map (t ≫ s) ≫ φ := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hf]
    have h2 : W'.Q.map g = W'.Q.map (t ≫ s) ≫ ψ := by
      rw [Functor.map_comp, Category.assoc, hg]
    have h3 : L.map (t ≫ f).left = L.map g.left := by
      rw [← hmap, ← hmap, h1, h2, Ψ.map_comp, Ψ.map_comp _ ψ, h]
    obtain ⟨e, r, hr, her⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).1 h3
    have h4 : W'.Q.map (t ≫ f) = W'.Q.map g := by
      have hr' : W' (Over.homMk r rfl : Over.mk (r ≫ d.hom) ⟶ d) := hr
      have := Localization.inverts W'.Q W' _ hr'
      rw [← cancel_epi (W'.Q.map (Over.homMk r rfl : Over.mk (r ≫ d.hom) ⟶ d)),
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext
      exact her
    have hts : W' (t ≫ s) := W'.comp_mem _ _ ht hs
    have := Localization.inverts W'.Q W' _ hts
    rw [← cancel_epi (W'.Q.map (t ≫ s)), ← h1, ← h2, h4]
  have hfull : Ψ.Full := by
    refine ⟨fun {a b} φ => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a', W'.Q.obj a' = a := ⟨_, Localization.Construction.objEquiv W' |>.right_inv a⟩
    obtain ⟨b, rfl⟩ : ∃ a', W'.Q.obj a' = b := ⟨_, Localization.Construction.objEquiv W' |>.right_inv b⟩
    let φ₀ : L.obj a.left ⟶ L.obj b.left := φ.left
    have hφ₀ : φ₀ ≫ L.map b.hom = L.map a.hom := Over.w φ
    obtain ⟨z, hz⟩ := Localization.exists_rightFraction L W φ₀
    have hz1 : L.map z.s ≫ φ₀ = L.map z.f := by rw [hz]; simp
    have h3 : L.map (z.f ≫ b.hom) = L.map (z.s ≫ a.hom) := by
      rw [Functor.map_comp, Functor.map_comp, ← hz1, Category.assoc, hφ₀]
    obtain ⟨e, r, hr, her⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).1 h3
    let c : Over A := Over.mk ((r ≫ z.s) ≫ a.hom)
    let s : c ⟶ a := Over.homMk (r ≫ z.s) rfl
    let f : c ⟶ b := Over.homMk (r ≫ z.f) (by
      dsimp [c]; rw [Category.assoc, Category.assoc]; exact her)
    have hs : W' s := W.comp_mem _ _ hr z.hs
    have i1 := Localization.inverts W'.Q W' _ hs
    refine ⟨inv (W'.Q.map s) ≫ W'.Q.map f, ?_⟩
    rw [← cancel_epi (Ψ.map (W'.Q.map s)), ← Functor.map_comp, IsIso.hom_inv_id_assoc]
    ext
    rw [Over.comp_left, hmap, hmap]
    change L.map (r ≫ z.f) = L.map (r ≫ z.s) ≫ φ₀
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hz1]
  have hess : Ψ.EssSurj := by
    refine ⟨fun Z => ?_⟩
    have := Localization.essSurj L W
    let B := L.objPreimage Z.left
    let e : L.obj B ≅ Z.left := L.objObjPreimageIso Z.left
    obtain ⟨z, hz⟩ := Localization.exists_rightFraction L W (e.hom ≫ Z.hom)
    have hz1 : L.map z.s ≫ e.hom ≫ Z.hom = L.map z.f := by
      have h : e.hom ≫ Z.hom = _ := hz
      rw [h]; simp
    have : IsIso (L.map z.s) := Localization.inverts L W _ z.hs
    refine ⟨W'.Q.obj (Over.mk z.f), ⟨Over.isoMk (Localization.isoOfHom L W z.s z.hs ≪≫ e) ?_⟩⟩
    change (L.map z.s ≫ e.hom) ≫ Z.hom = L.map z.f
    rw [Category.assoc]
    exact hz1
  exact { inverts := hinv, isEquivalence := { } }
end

theorem pres_of_iso_aux {X : Scheme.{u}} {M N : SheafOfModules.{u} X.ringCatSheaf} (e : M ≅ N)
    (p : SheafOfModules.Presentation.{u, u, u} M) :
    Nonempty (SheafOfModules.Presentation.{u, u, u} N) :=
  ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u} e.hom p⟩

/-- presentations transport along isomorphisms -/
theorem pres_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (p : SheafOfModules.Presentation.{u, u, u} (R := X.ringCatSheaf) M) :
    Nonempty (SheafOfModules.Presentation.{u, u, u} (R := X.ringCatSheaf) N) :=
  pres_of_iso_aux (M := M) (N := N) e p

/-- a presentation of the restriction to an open gives a presentation of `over` -/
theorem presentation_over {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (p : SheafOfModules.Presentation.{u, u, u} (R := (U : Scheme.{u}).ringCatSheaf)
      (M.restrict U.ι)) :
    Nonempty (SheafOfModules.Presentation.{u, u, u}
      ((SheafOfModules.overFunctor X.ringCatSheaf U).obj M)) := by
  let e : SheafOfModules (X.ringCatSheaf.over U) ≌
    SheafOfModules (U : Scheme.{u}).ringCatSheaf := Scheme.Modules.overEquiv U
  have i1 : PreservesColimitsOfSize.{u, u} e.inverse :=
    e.symm.toAdjunction.leftAdjoint_preservesColimits
  let u1 : e.functor.obj (SheafOfModules.unit _) ≅
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
      Scheme.Modules.restrictUnitIso U.ι
  let uiso : e.inverse.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
    e.inverse.mapIso u1.symm ≪≫ (e.unitIso.app _).symm
  let m1 : e.functor.obj ((SheafOfModules.overFunctor X.ringCatSheaf U).obj M) ≅ M.restrict U.ι :=
    (Scheme.Modules.overFunctorEquiv U).app M
  let miso : e.inverse.obj (M.restrict U.ι) ≅ (SheafOfModules.overFunctor X.ringCatSheaf U).obj M :=
    e.inverse.mapIso m1.symm ≪≫ (e.unitIso.app _).symm
  exact ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u} miso.hom (p.map e.inverse uiso.symm)⟩

/-- a module whose restrictions to all affine opens are quasi-coherent is quasi-coherent -/
theorem qcoh_of_affine {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), (M.restrict hU.fromSpec).IsQuasicoherent) :
    M.IsQuasicoherent := by
  have key : ∀ U : X.affineOpens, Nonempty (SheafOfModules.Presentation
      ((SheafOfModules.overFunctor X.ringCatSheaf U.1).obj M)) := by
    intro U
    have hU : IsAffineOpen U.1 := U.2
    have := h U.1 hU
    have i2 : IsIso (M.restrict hU.fromSpec).fromTildeΓ :=
      (isQuasicoherent_iff_isIso_fromTildeΓ _).1 this
    let N := (modulesSpecToSheaf.obj (M.restrict hU.fromSpec)).obj.obj (.op ⊤)
    have p0 : (tilde N).Presentation := presentationTilde N Set.univ (by simp) _ (Submodule.span_eq _)
    obtain ⟨p1⟩ := pres_of_iso (@asIso _ _ _ _ _ i2) p0
    have p2 := Scheme.Modules.presentationRestrict hU.isoSpec.hom p1
    obtain ⟨p3⟩ : Nonempty (SheafOfModules.Presentation.{u, u, u}
        (R := (U.1 : Scheme.{u}).ringCatSheaf) (M.restrict U.1.ι)) := by
      let j : (M.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ M.restrict U.1.ι :=
        ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app M).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr (by simp)).app M
      exact pres_of_iso j p2
    exact presentation_over M U.1 p3
  let q : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) M :=
    { I := X.affineOpens
      X := fun U => U.1
      coversTop := by
        refine (Opens.coversTop_iff _ _).2 ?_
        exact iSup_affineOpens_eq_top X
      presentation := fun U => (key U).some }
  exact q.isQuasicoherent

theorem qcoh_biprod {X : Scheme.{u}} (M N : X.Modules) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) : (M ⊞ N : X.Modules).IsQuasicoherent := by
  refine qcoh_of_affine _ fun U hU => ?_
  let F := Scheme.Modules.restrictFunctor hU.fromSpec
  have i1 : (M.restrict hU.fromSpec).IsQuasicoherent := inferInstance
  have i2 : (N.restrict hU.fromSpec).IsQuasicoherent := inferInstance
  have f1 : F.IsLeftAdjoint := inferInstance
  have f2 : PreservesColimitsOfShape (Discrete WalkingPair) F := inferInstance
  have f3 : F.PreservesZeroMorphisms := inferInstance
  have f4 : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let T := tilde.functor Γ(X, U)
  have t1 : T.IsLeftAdjoint := inferInstanceAs (tilde.functor Γ(X, U)).IsLeftAdjoint
  have t2 : PreservesColimitsOfShape (Discrete WalkingPair) T := inferInstance
  have t3 : T.PreservesZeroMorphisms := inferInstance
  have t4 : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  obtain ⟨A, ⟨a⟩⟩ : T.essImage (M.restrict hU.fromSpec) := by
    rw [essImage_tilde]; exact i1
  obtain ⟨B, ⟨b⟩⟩ : T.essImage (N.restrict hU.fromSpec) := by
    rw [essImage_tilde]; exact i2
  have : T.essImage (F.obj (M ⊞ N)) :=
    ⟨A ⊞ B, ⟨T.mapBiprod _ _ ≪≫ biprod.mapIso a b ≪≫ (F.mapBiprod _ _).symm⟩⟩
  rw [essImage_tilde] at this
  exact this

theorem key {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
    {mB : Module A B} {mB' : Module A B'} (ρ : B →+* B') (θ : A →+* B)
    (h1 : ∀ (a : A) (x : B), a • x = θ a * x) (h2 : ∀ (a : A) (x : B'), a • x = ρ (θ a) * x)
    (f : A) (hloc : @IsLocalization.Away B _ (θ f) B' _ ρ.toAlgebra)
    (φ : B →ₗ[A] B') (hφ : ∀ x, φ x = ρ x) :
    IsLocalizedModule (.powers f) φ := by
  let _ := ρ.toAlgebra
  have hpow : ∀ n : ℕ, IsUnit (ρ (θ (f ^ n))) := fun n => by
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B') (θ f)).pow n
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    obtain ⟨v, hv⟩ := hpow n
    have : ∀ x : B', (algebraMap A (Module.End A B') (f ^ n)) x = v * x := by
      intro x
      rw [Module.algebraMap_end_apply, h2, hv]
    constructor
    · intro x y hxy
      dsimp only at hxy
      rw [this, this] at hxy
      exact v.isUnit.mul_left_cancel hxy
    · intro y
      exact ⟨↑v⁻¹ * y, by rw [this]; simp⟩
  · intro y
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (θ f)) y
    refine ⟨⟨b, ⟨_, n, rfl⟩⟩, ?_⟩
    change (f ^ n) • y = φ b
    rw [h2, hφ, map_pow, mul_comm]
    exact h
  · intro x y h
    rw [hφ, hφ] at h
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (θ f)) h
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    change (f ^ n) • x = (f ^ n) • y
    rw [h1, h1, map_pow]
    exact hc

theorem res_comm {X Y Z : Scheme.{u}} (i : Y ⟶ X) (g : Z ⟶ X) [IsOpenImmersion g]
    {W W' : Z.Opens} (h : W ≤ W') (hle : i ⁻¹ᵁ (g ''ᵁ W) ≤ i ⁻¹ᵁ (g ''ᵁ W')) :
    Z.presheaf.map (homOfLE h).op ≫ (g.appIso W).inv ≫ i.app _ =
      (g.appIso W').inv ≫ i.app _ ≫ Y.presheaf.map (homOfLE hle).op := by
  rw [Scheme.Hom.appIso_inv_naturality_assoc, Scheme.Hom.naturality]
  rfl

theorem qcoh_pushforward {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] :
    (pushforwardStructureSheaf i).IsQuasicoherent := by
  refine qcoh_of_affine _ fun U hU => (isQuasicoherent_iff_isIso_fromTildeΓ _).2
    ((isIso_fromTildeΓ_iff_isLocalizing _).2 fun f => ?_)
  let θ₁ : Γ(X, U) →+* Γ(Y, i ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤)) :=
    (i.app _).hom.comp ((hU.fromSpec.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso Γ(X, U)).inv.hom)
  have hV : IsAffineOpen (i ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤)) := by
    have : hU.fromSpec ''ᵁ ⊤ = U := by simp
    rw [this]
    exact hU.preimage i
  have hle : i ⁻¹ᵁ (hU.fromSpec ''ᵁ (PrimeSpectrum.basicOpen f)) ≤ i ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤) :=
    i.preimage_mono (hU.fromSpec.image_mono le_top)
  have he : i ⁻¹ᵁ (hU.fromSpec ''ᵁ (PrimeSpectrum.basicOpen f)) = Y.basicOpen (θ₁ f) := by
    change _ = Y.basicOpen (i.app _ ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv f)))
    rw [← Scheme.preimage_basicOpen, ← Scheme.image_basicOpen, basicOpen_eq_of_affine]
  have hloc := hV.isLocalization_of_eq_basicOpen (θ₁ f) (homOfLE hle) he
  refine key (A := Γ(X, U)) (B := Γ(Y, i ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤)))
    (B' := Γ(Y, i ⁻¹ᵁ (hU.fromSpec ''ᵁ (PrimeSpectrum.basicOpen f))))
    (Y.presheaf.map (homOfLE hle).op).hom θ₁ ?_ ?_ f hloc _ ?_
  · intro a x
    change _ * x = θ₁ a * x
    congr 1
  · intro a x
    change _ * x = (Y.presheaf.map (homOfLE hle).op).hom (θ₁ a) * x
    congr 1
    have hc := res_comm i hU.fromSpec
      (show (PrimeSpectrum.basicOpen f : (Spec Γ(X, U)).Opens) ≤ ⊤ from le_top) hle
    exact congrArg (fun g => g.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom a)) hc
  · intro x
    rfl

theorem isZero_iff {X Y : Scheme.{u}} (i : Y ⟶ X) :
    IsZero (pushforwardStructureSheaf i) ↔ IsEmpty Y := by
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h1 := (IsZero.iff_id_eq_zero _).1 h
    have h2 := congrArg (fun φ : pushforwardStructureSheaf i ⟶ pushforwardStructureSheaf i =>
      (Scheme.Modules.Hom.app φ ⊤).hom (show Γ(pushforwardStructureSheaf i, ⊤) from
        (1 : Γ(Y, i ⁻¹ᵁ ⊤)))) h1
    have h3 : (1 : Γ(Y, i ⁻¹ᵁ ⊤)) = 0 := h2
    have : Nonempty (i ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨hne.some, trivial⟩⟩
    have := Scheme.component_nontrivial Y (i ⁻¹ᵁ ⊤)
    exact one_ne_zero h3
  · intro h
    rw [IsZero.iff_id_eq_zero]
    ext U x
    have : Subsingleton Γ(Y, i ⁻¹ᵁ U) := inferInstance
    exact Subsingleton.elim (α := Γ(Y, i ⁻¹ᵁ U)) _ _

instance (X : Scheme.{u}) : (isQCoh X).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    let e' : @Iso (SheafOfModules X.ringCatSheaf) _ M N := e
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e' h

instance hasBB (X : Scheme.{u}) : HasBinaryBiproducts (QCoh X) where
  has_binary_biproduct P Q := HasBinaryBiproduct.mk
    { bicone :=
        { pt := ⟨P.obj ⊞ Q.obj, qcoh_biprod _ _ P.property Q.property⟩
          fst := ObjectProperty.homMk biprod.fst
          snd := ObjectProperty.homMk biprod.snd
          inl := ObjectProperty.homMk biprod.inl
          inr := ObjectProperty.homMk biprod.inr
          inl_fst := by ext : 1; exact biprod.inl_fst
          inl_snd := by ext : 1; exact biprod.inl_snd
          inr_fst := by ext : 1; exact biprod.inr_fst
          inr_snd := by ext : 1; exact biprod.inr_snd }
      isBilimit := isBinaryBilimitOfTotal _ (by ext : 1; exact biprod.total) }

open ZeroObject in
instance (X : Scheme.{u}) : (isBounded X).ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0,
    Functor.map_isZero _ (isZero_zero _), 0, 0,
      inferInstanceAs (CochainComplex.IsStrictlyGE (0 : CochainComplex (QCoh X) ℤ) 0),
      inferInstanceAs (CochainComplex.IsStrictlyLE (0 : CochainComplex (QCoh X) ℤ) 0)⟩

instance (X : Scheme.{u}) : (isBounded X).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK := by
        obtain ⟨K : CochainComplex _ _, rfl⟩ := K.quotient_obj_surjective
        obtain ⟨a, b, ha, hb⟩ := hK
        have ha' : K.IsStrictlyGE a := ha
        have hb' : K.IsStrictlyLE b := hb
        rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
        exact ⟨a - n, b - n, K.isStrictlyGE_shift a n (a - n) (by lia),
          K.isStrictlyLE_shift b n (b - n) (by lia)⟩ }

theorem LE_mappingCone {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (n₁ n₂ n : ℤ) [K.IsStrictlyLE n₁] [L.IsStrictlyLE n₂] (hn₁ : n₁ ≤ n + 1)
    (hn₂ : n₂ ≤ n) :
    (CochainComplex.mappingCone f).IsStrictlyLE n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  simp only [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE n₁ _, L.isZero_of_isStrictlyLE n₂ _⟩

instance (X : Scheme.{u}) : (isBounded X).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨a₁, b₁, ha₁, hb₁⟩ := h₁
    obtain ⟨a₂, b₂, ha₂, hb₂⟩ := h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, ?_,
      ⟨Pretriangulated.Triangle.π₃.mapIso (Pretriangulated.isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    · exact ⟨min (a₁ - 1) a₂, max b₁ b₂,
        CochainComplex.isStrictlyGE_mappingCone (K := T.obj₁.as) (L := T.obj₂.as) f a₁ a₂ _
          (by simp) (by simp),
        LE_mappingCone (K := T.obj₁.as) (L := T.obj₂.as) f b₁ b₂ _ (by omega) (by omega)⟩
    · exact (Category.comp_id _).trans (hf.symm.trans (Category.id_comp _).symm)

instance (X : Scheme.{u}) : (isBounded X).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

instance qisRight (X : Scheme.{u}) : (qis X).HasRightCalculusOfFractions := by
  have : qis X = ((HomotopyCategory.subcategoryAcyclic X.Modules).inverseImage
      ((isBounded X).ι ⋙ (isQCoh X).ι.mapHomotopyCategory (.up ℤ))).trW := by
    ext K L f
    rw [ObjectProperty.inverseImage_trW_iff, qis, HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    rfl
  rw [this]
  infer_instance

theorem forget_isEquivalence {C : Type*} [Category C] {A : C} (h : IsTerminal A) :
    (Over.forget A).IsEquivalence where
  faithful := inferInstance
  full := ⟨fun {_ _} f => ⟨Over.homMk f (h.hom_ext _ _), rfl⟩⟩
  essSurj := ⟨fun B => ⟨Over.mk (h.from B), ⟨Iso.refl _⟩⟩⟩

/-- the zeroth cohomology sheaf -/
noncomputable def coh0 (X : Scheme.{u}) : Kb X ⥤ X.Modules :=
  ((isBounded X).ι ⋙ (isQCoh X).ι.mapHomotopyCategory (.up ℤ)) ⋙
    HomotopyCategory.homologyFunctor X.Modules (.up ℤ) 0

noncomputable def coh0Iso {X : Scheme.{u}} (F : QCoh X) : (coh0 X).obj (deg0 F) ≅ F.obj :=
  (HomotopyCategory.homologyFunctorFactors X.Modules (.up ℤ) 0).app
      (((isQCoh X).ι.mapHomologicalComplex (.up ℤ)).obj
        ((HomologicalComplex.single _ (.up ℤ) 0).obj F)) ≪≫
    (HomologicalComplex.homologyFunctor X.Modules (.up ℤ) 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (isQCoh X).ι (.up ℤ) 0).app F) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 F.obj

instance (X : Scheme.{u}) : (coh0 X).PreservesZeroMorphisms := by
  unfold coh0
  infer_instance

theorem isZero_of_slice {X : Scheme.{u}} (F : QCoh X) {A : Type*} [Category A] [Preadditive A]
    (e : Over ((toDb X).obj (deg0 F)) ≌ A) : IsZero F.obj := by
  have hinv : (qis X).IsInvertedBy (coh0 X) := fun _ _ f hf => hf 0
  let H : Db X ⥤ X.Modules := Localization.lift (coh0 X) hinv (toDb X)
  let α : toDb X ⋙ H ≅ coh0 X := Localization.fac (coh0 X) hinv (toDb X)
  let g : Over.mk (𝟙 ((toDb X).obj (deg0 F))) ⟶ Over.mk ((toDb X).map (0 : deg0 F ⟶ deg0 F)) :=
    e.functor.preimage 0
  have hg : g.left ≫ (toDb X).map (0 : deg0 F ⟶ deg0 F) = 𝟙 _ := Over.w g
  have h0 : H.map ((toDb X).map (0 : deg0 F ⟶ deg0 F)) = 0 := by
    have := α.hom.naturality (0 : deg0 F ⟶ deg0 F)
    have e0 : (coh0 X).map (0 : deg0 F ⟶ deg0 F) = 0 := Functor.map_zero _ _ _
    rw [e0, comp_zero] at this
    rw [← cancel_mono (α.hom.app (deg0 F)), zero_comp]
    exact this
  have h1 : 𝟙 (H.obj ((toDb X).obj (deg0 F))) = 0 := by
    have := congrArg (fun φ => H.map φ) hg
    rw [H.map_comp, h0, comp_zero, H.map_id] at this
    exact this.symm
  have h2 : IsZero (H.obj ((toDb X).obj (deg0 F))) := (IsZero.iff_id_eq_zero _).2 h1
  exact (h2.of_iso (α.symm.app (deg0 F))).of_iso (coh0Iso F).symm

theorem isTerminal_toDb {X : Scheme.{u}} (F : QCoh X) (hF : IsZero F) :
    Nonempty (IsTerminal ((toDb X).obj (deg0 F))) := by
  have h0 : IsZero (deg0 F) := by
    refine IsZero.of_full_of_faithful_of_isZero (isBounded X).ι _ ?_
    exact (HomotopyCategory.quotient _ _).map_isZero
      ((HomologicalComplex.single _ (.up ℤ) 0).map_isZero hF)
  have hs : ∀ Z : Db X, ∃ K : Kb X, (toDb X).obj K = Z := fun Z =>
    ⟨_, (Localization.Construction.objEquiv (qis X)).right_inv Z⟩
  have hroof : ∀ {K : Kb X} (m : (toDb X).obj K ⟶ (toDb X).obj (deg0 F)),
      ∃ (K' : Kb X) (s : K' ⟶ K) (_ : qis X s), (toDb X).map s ≫ m = (toDb X).map 0 := by
    intro K m
    obtain ⟨z, hz⟩ := Localization.exists_rightFraction (toDb X) (qis X) m
    refine ⟨z.X', z.s, z.hs, ?_⟩
    rw [hz, h0.eq_of_tgt 0 z.f]
    simp
  have ex : ∀ Z : Db X, Nonempty (Z ⟶ (toDb X).obj (deg0 F)) := by
    intro Z
    obtain ⟨K, rfl⟩ := hs Z
    exact ⟨(toDb X).map 0⟩
  have un : ∀ (Z : Db X) (m m' : Z ⟶ (toDb X).obj (deg0 F)), m = m' := by
    intro Z m m'
    obtain ⟨K, rfl⟩ := hs Z
    obtain ⟨K₁, s, hs1, h1⟩ := hroof m
    obtain ⟨K₂, t, ht, h2⟩ := hroof ((toDb X).map s ≫ m')
    have i1 : IsIso ((toDb X).map s) := Localization.inverts (toDb X) (qis X) _ hs1
    have i2 : IsIso ((toDb X).map t) := Localization.inverts (toDb X) (qis X) _ ht
    rw [← cancel_epi ((toDb X).map s), ← cancel_epi ((toDb X).map t), h2, h1, ← Functor.map_comp,
      comp_zero]
  exact ⟨IsTerminal.ofUniqueHom (fun Z => (ex Z).some) fun Z m => un Z _ _⟩

end MO496416

open MO496416 in
theorem OMA.solution : type_of% @OMA.S_mo_496416_c2.main := by
  intro X Y i _
  refine ⟨qcoh_pushforward i, ?_⟩
  intro F
  have hF : IsZero F ↔ IsEmpty Y := by
    rw [← isZero_iff i]
    exact ⟨fun h => (isQCoh X).ι.map_isZero h,
      fun h => IsZero.of_full_of_faithful_of_isZero (isQCoh X).ι _ h⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_⟩
    let g : Over.mk (𝟙 F) ⟶ Over.mk (0 : F ⟶ F) := 0
    have hg : g.left ≫ (0 : F ⟶ F) = 𝟙 F := Over.w g
    rw [comp_zero] at hg
    exact hF.1 ((IsZero.iff_id_eq_zero _).2 hg.symm)
  · intro hY
    have := forget_isEquivalence (hF.2 hY).isTerminal
    exact ⟨Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful (Over.forget F))⟩
  · rintro A _ _ _ ⟨e⟩
    exact (isZero_iff i).1 (isZero_of_slice F e)
  · rintro A _ _ ⟨e⟩
    exact (isZero_iff i).1 (isZero_of_slice F e)
  · intro hY
    exact ⟨forget_isEquivalence (hF.2 hY).isTerminal, forget_isEquivalence (isTerminal_toDb F (hF.2 hY)).some⟩
  · exact slice_isLocalization (toDb X) (qis X) (deg0 F)
