import OMAStatements.S_mo_336630_c2
import Mathlib

/-!
Proof of mo-336630-c2. Source of the counterexample: the comment of naf (ulrich) at
https://mathoverflow.net/questions/336630 (a cuspidal rational curve). The proof that it works is our own write-up:
the curve is the scheme-theoretic image of t ↦ [1 : t² : t³] in the projective plane; the first cohomology group is
nonzero by the Mayer-Vietoris sequence for its two standard charts; maps to an abelian variety are constant by a
rigidity argument for the multiplicative group acting on the curve.
-/

section S1
open CategoryTheory Opposite TopologicalSpace Limits Abelian

namespace Coh

variable {T : Type} [TopologicalSpace T]

abbrev J (T : Type) [TopologicalSpace T] := Opens.grothendieckTopology T

noncomputable abbrev fr (U : Opens T) : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  yoneda.obj U ⋙ AddCommGrpCat.free

noncomputable def constIso :
    (Functor.const (Opens T)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ≅ fr (⊤ : Opens T) :=
  NatIso.ofComponents (fun U => AddEquiv.toAddCommGrpIso
    (AddEquiv.ulift.trans
      (letI : Unique (unop U ⟶ (⊤ : Opens T)) := ⟨⟨homOfLE le_top⟩, fun _ => Subsingleton.elim _ _⟩
       (FreeAbelianGroup.uniqueEquiv (unop U ⟶ (⊤ : Opens T))).symm)))
    (by
      intro U V f
      ext x
      have := x
      change (x.down • FreeAbelianGroup.of _ : FreeAbelianGroup (unop V ⟶ (⊤ : Opens T))) =
        FreeAbelianGroup.map (fun g => f.unop ≫ g) (x.down • FreeAbelianGroup.of _)
      rw [map_zsmul, FreeAbelianGroup.map_of_apply]
      congr 1)

lemma sub1 (F : Sheaf (J T) AddCommGrpCat.{0}) (h : Subsingleton (F.H 1)) :
    Subsingleton (F.H' 1 (⊤ : Opens T)) := by
  let e : (constantSheaf (J T) AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ≅
      (presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr ⊤) :=
    (presheafToSheaf (J T) AddCommGrpCat.{0}).mapIso constIso
  refine ⟨fun x y => ?_⟩
  change Ext ((presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr ⊤)) F 1 at x y
  have hx : ∀ x : Ext ((presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr ⊤)) F 1, x = 0 := by
    intro x
    have h1 : (Ext.mk₀ e.hom).comp x (zero_add 1) = 0 := Subsingleton.elim (α := F.H 1) _ _
    have h2 : (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add 1)) (zero_add 1) = x := by
      rw [Ext.mk₀_comp_mk₀_assoc]
      simp
    rw [← h2, h1]; simp
  rw [hx x, hx y]

/-- evaluation at the universal element -/
noncomputable def Phi (F : Sheaf (J T) AddCommGrpCat.{0}) (U : Opens T)
    (φ : (presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr U) ⟶ F) : F.obj.obj (op U) :=
  ((toSheafify (J T) (fr U) ≫ φ.hom).app (op U)) (FreeAbelianGroup.of (𝟙 U))

lemma Phi_surj (F : Sheaf (J T) AddCommGrpCat.{0}) (U : Opens T) (s : F.obj.obj (op U)) :
    ∃ φ, Phi F U φ = s := by
  let ψ : fr U ⟶ F.obj :=
    { app := fun V => AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun i => F.obj.map (Quiver.Hom.op i) s))
      naturality := by
        intro V W f
        refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun i => ?_)
        change FreeAbelianGroup.lift _ (FreeAbelianGroup.map (fun g => f.unop ≫ g) (FreeAbelianGroup.of i)) =
          F.obj.map f (FreeAbelianGroup.lift _ (FreeAbelianGroup.of i))
        rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          op_comp, F.obj.map_comp]
        rfl }
  refine ⟨⟨sheafifyLift (J T) ψ F.property⟩, ?_⟩
  simp only [Phi, toSheafify_sheafifyLift]
  change FreeAbelianGroup.lift _ (FreeAbelianGroup.of (𝟙 U)) = s
  rw [FreeAbelianGroup.lift_apply_of]
  simp

lemma Phi_sub (F : Sheaf (J T) AddCommGrpCat.{0}) (U : Opens T) (φ ψ) :
    Phi F U (φ - ψ) = Phi F U φ - Phi F U ψ := by
  rfl

lemma Phi_map (F : Sheaf (J T) AddCommGrpCat.{0}) {U V : Opens T} (i : U ⟶ V) (φ) :
    Phi F U ((presheafToSheaf (J T) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ φ) = F.obj.map i.op (Phi F V φ) := by
  let φ' := toSheafify (J T) (fr V) ≫ φ.hom
  have h1 : toSheafify (J T) (fr U) ≫ ((presheafToSheaf (J T) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ φ).hom =
      Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free ≫ φ' := by
    have := toSheafify_naturality (J T) (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)
    change _ ≫ sheafifyMap (J T) _ ≫ φ.hom = _
    rw [← Category.assoc, ← this, Category.assoc]
  have h2 := ConcreteCategory.congr_hom (φ'.naturality i.op) (FreeAbelianGroup.of (𝟙 V))
  unfold Phi
  rw [h1]
  refine Eq.trans ?_ h2
  change φ'.app (op U) (FreeAbelianGroup.map (fun g => g ≫ i) (FreeAbelianGroup.of (𝟙 U))) =
    φ'.app (op U) (FreeAbelianGroup.map (fun g => i ≫ g) (FreeAbelianGroup.of (𝟙 V)))
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
  congr 1

theorem cech (F : Sheaf (J T) AddCommGrpCat.{0}) (U V : Opens T) (hUV : U ⊔ V = ⊤)
    (h : Subsingleton (F.H 1)) (s : F.obj.obj (op (U ⊓ V))) :
    ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
      s = F.obj.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op a -
        F.obj.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op b := by
  let S := Opens.mayerVietorisSquare U V
  have h4 : Subsingleton (F.H' 1 S.X₄) := by
    change Subsingleton (F.H' 1 (U ⊔ V))
    rw [hUV]; exact sub1 F h
  obtain ⟨φ, rfl⟩ := Phi_surj F _ s
  have ex := (S.sequence_exact F 0 1 rfl).exact 1
  rw [ShortComplex.ab_exact_iff] at ex
  obtain ⟨y, hy⟩ := ex (Ext.mk₀ φ : F.H' 0 S.X₁) (Subsingleton.elim (α := F.H' 1 S.X₄) _ _)
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective y
  have hy' : S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨y₁, y₂⟩) = (Ext.mk₀ φ : F.H' 0 S.X₁) := hy
  rw [GrothendieckTopology.MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply] at hy'
  obtain ⟨φ₁, rfl⟩ : ∃ φ₁ : (presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr U) ⟶ F, Ext.mk₀ φ₁ = y₁ := (Ext.mk₀_bijective _ _).2 y₁
  obtain ⟨φ₂, rfl⟩ : ∃ φ₂ : (presheafToSheaf (J T) AddCommGrpCat.{0}).obj (fr V) ⟶ F, Ext.mk₀ φ₂ = y₂ := (Ext.mk₀_bijective _ _).2 y₂
  refine ⟨Phi F U φ₁, Phi F V φ₂, ?_⟩
  have e1 := Phi_map F (homOfLE inf_le_left : U ⊓ V ⟶ U) φ₁
  have e2 := Phi_map F (homOfLE inf_le_right : U ⊓ V ⟶ V) φ₂
  refine Eq.trans ?_ (congrArg₂ (· - ·) e1 e2)
  refine Eq.trans ?_ (Phi_sub F _ _ _)
  refine congrArg (Phi F (U ⊓ V)) ?_
  apply (Ext.mk₀_bijective _ _).1
  have hs : ∀ {A B : Sheaf (J T) AddCommGrpCat.{0}} (f g : A ⟶ B), Ext.mk₀ (f - g) = Ext.mk₀ f - Ext.mk₀ g := by
    intro A B f g
    rw [eq_sub_iff_add_eq, ← Ext.mk₀_add, sub_add_cancel]
  rw [hs]
  exact hy'.symm.trans (congrArg₂ (· - ·) (Ext.mk₀_comp_mk₀ _ _) (Ext.mk₀_comp_mk₀ _ _))

end Coh

end S1

section S2
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace PrJ

open OMA.S_mo_336630_c2

section ev
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- evaluate a degree-zero fraction at a vector -/
noncomputable def ev (f : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → R) (hv : IsUnit (aeval v f)) :
    Away (grading 2) f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f (g := (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R).toRingHom) hv).comp
    (algebraMap (Away (grading 2) f) (Localization.Away f))

lemma ev_mk {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (v : Fin 3 → R) (hv : IsUnit (aeval v f))
    (n : ℕ) (a) (ha : a ∈ grading 2 (n • d)) :
    ev f v hv (Away.mk (grading 2) hf n a ha) * (aeval v f) ^ n = aeval v a := by
  unfold ev
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h1 := IsLocalization.Away.lift_eq (S := Localization.Away f) f
    (g := (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R).toRingHom) hv
  have h2 : (aeval v f) ^ n = (IsLocalization.Away.lift (S := Localization.Away f) f
    (g := (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R).toRingHom) hv) (algebraMap _ _ (f ^ n)) := by
    rw [h1]; simp
  rw [h2, ← map_mul]
  refine Eq.trans (congrArg _ (IsLocalization.mk'_spec (Localization.Away f) a
    (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))) ?_
  rw [h1]
  rfl

lemma ev_ext {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (v : Fin 3 → R) (hv : IsUnit (aeval v f))
    (φ : Away (grading 2) f →+* R)
    (h : ∀ (n : ℕ) (a) (ha : a ∈ grading 2 (n • d)),
      φ (Away.mk (grading 2) hf n a ha) * (aeval v f) ^ n = aeval v a) : φ = ev f v hv := by
  ext x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading 2) hf x
  exact (hv.pow n).mul_left_injective ((h n a ha).trans (ev_mk hf v hv n a ha).symm)

lemma ev_comp {S : Type} [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (v : Fin 3 → R) (hv : IsUnit (aeval v f))
    (w : Fin 3 → S) (hw : IsUnit (aeval w f)) (hvw : ∀ i, φ (v i) = w i) :
    (φ : R →+* S).comp (ev f v hv) = ev f w hw := by
  have key : ∀ a : MvPolynomial (Fin 3) ℂ, φ (aeval v a : R) = (aeval w a : S) := by
    have h : φ.comp (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R) = aeval w := by ext i; simp [hvw]
    exact fun a => DFunLike.congr_fun h a
  apply ev_ext hf
  intro n a ha
  rw [← key, ← map_pow, ← key, ← ev_mk hf v hv n a ha, map_mul]
  rfl

lemma aeval_smul_hom {d : ℕ} {a : MvPolynomial (Fin 3) ℂ} (ha : a ∈ grading 2 d) (u : R) (v : Fin 3 → R) :
    aeval (fun i => u * v i) a = u ^ d * aeval v a := by
  have ha' : a.IsHomogeneous d := ha
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := ha' (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

lemma ev_smul {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (v w : Fin 3 → R) (hv : IsUnit (aeval v f))
    (hw : IsUnit (aeval w f)) (u : R) (hvw : ∀ i, w i = u * v i) : ev f w hw = ev f v hv := by
  symm
  apply ev_ext hf
  intro n a ha
  obtain rfl : w = fun i => u * v i := funext hvw
  rw [aeval_smul_hom hf, aeval_smul_hom ha, ← ev_mk hf v hv n a ha]
  simp only [smul_eq_mul]
  ring

/-- the corresponding morphism to the projective plane -/
noncomputable def Jm (f : MvPolynomial (Fin 3) ℂ) {d : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) (v : Fin 3 → R)
    (hv : IsUnit (aeval v f)) : Spec (CommRingCat.of R) ⟶ Proj (grading 2) :=
  Spec.map (CommRingCat.ofHom (ev f v hv)) ≫ Proj.awayι (grading 2) f hf hd

lemma Jm_mul {f g : MvPolynomial (Fin 3) ℂ} {d e : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) (hg : g ∈ grading 2 e)
    (v : Fin 3 → R) (hv : IsUnit (aeval v f)) {x : MvPolynomial (Fin 3) ℂ} (hx : x = f * g) (hx' : x ∈ grading 2 (d + e))
    (hv' : IsUnit (aeval v x)) :
    Jm x hx' (by omega) v hv' = Jm f hf hd v hv := by
  have : ev f v hv = (ev x v hv').comp (awayMap (grading 2) hg hx) := by
    symm
    apply ev_ext hf
    intro n a ha
    rw [RingHom.comp_apply]
    have h1 : awayMap (grading 2) hg hx (Away.mk (grading 2) hf n a ha) =
        Away.mk (grading 2) hx' n (a * g ^ n) (by
          have := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)
          rwa [← smul_add] at this) := by
      ext
      erw [val_awayMap_mk]
      rw [Away.val_mk]
    rw [h1]
    have h2 := ev_mk hx' v hv' n (a * g ^ n) (by
          have := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)
          rwa [← smul_add] at this)
    have hgu : IsUnit (aeval v g ^ n) := by
      refine IsUnit.pow n (isUnit_of_dvd_unit ?_ hv')
      rw [hx, map_mul]; exact dvd_mul_left _ _
    apply hgu.mul_left_injective
    change _ * _ * _ = _ * _
    rw [mul_assoc, ← mul_pow, ← map_mul, ← hx, h2, map_mul, map_pow]
  rw [Jm, Jm, this, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  congr 1
  exact (Proj.SpecMap_awayMap_awayι (grading 2) hf hd hg hx).symm

lemma Jm_base {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) (v : Fin 3 → R)
    (hv : IsUnit (aeval v f)) :
    Jm f hf hd v hv ≫ Proj.toSpecZero (grading 2) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading 2 0))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  rw [Jm, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  have h := ev_mk hf v hv 0 (C c) (by rw [zero_smul]; exact MvPolynomial.isHomogeneous_C _ c)
  simp only [pow_zero, mul_one, aeval_C] at h
  rw [← h]
  change ev f v hv (fromZeroRingHom (grading 2) (Submonoid.powers f) (algebraMap ℂ (grading 2 0) c)) = _
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  change Localization.mk _ _ = _
  congr 1

end ev
end PrJ

end S2

section S3
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Polynomial Topology
open scoped MonObj

namespace Grp3

noncomputable abbrev SC : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable def sp (R : Type) [CommRing R] [Algebra ℂ R] : Over SC :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

noncomputable def spm {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) :
    sp S ⟶ sp R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : R →+* S))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

lemma spm_comp {R S T : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
    (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] T) : spm ψ ≫ spm φ = spm (ψ.comp φ) := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

instance (Y : Over SC) : Subsingleton (Y ⟶ sp ℂ) := by
  refine ⟨fun f g => ?_⟩
  ext1
  have hf := Over.w f
  have hg := Over.w g
  have : (sp ℂ).hom = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = _
    exact Spec.map_id _
  rw [this] at hf hg
  have hf' : f.left = Y.hom := (Category.comp_id _).symm.trans hf
  have hg' : g.left = Y.hom := (Category.comp_id _).symm.trans hg
  rw [hf', hg']

noncomputable def z (x : ℂ) : sp ℂ ⟶ sp ℂ[X] := spm (Polynomial.aeval x)

abbrev pt : SC := IsLocalRing.closedPoint ℂ

lemma mem_basic {R : Type} [CommRing R] (φ : R →+* ℂ) (r : R) :
    Spec.map (CommRingCat.ofHom φ) pt ∈ PrimeSpectrum.basicOpen r ↔ φ r ≠ 0 := by
  change ¬ (φ r ∈ IsLocalRing.maximalIdeal ℂ) ↔ _
  simp

lemma top_of_points (O : (Spec (CommRingCat.of ℂ[X])).Opens)
    (h : ∀ a : ℂ, (z a).left pt ∈ O) : O = ⊤ := by
  rw [eq_top_iff]
  intro P _
  have hP : ∃ a : ℂ, ∀ r ∈ P.asIdeal, r.eval a = 0 := by
    obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal P.asIdeal).principal
    have hp' : ∀ r ∈ P.asIdeal, p ∣ r := by
      intro r hr; rw [hp] at hr; exact Ideal.mem_span_singleton.mp hr
    by_cases h0 : p = 0
    · exact ⟨0, fun r hr => by rw [h0] at hp'; rw [zero_dvd_iff.mp (hp' r hr)]; simp⟩
    · have hd : p.degree ≠ 0 := by
        intro hd
        apply P.isPrime.ne_top
        rw [hp]
        exact Ideal.span_singleton_eq_top.mpr (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hd
      refine ⟨a, fun r hr => ?_⟩
      obtain ⟨t, rfl⟩ := hp' r hr
      rw [eval_mul, ha.eq_zero, zero_mul]
  obtain ⟨a, ha⟩ := hP
  have hs : P ⤳ (z a).left pt := by
    refine (PrimeSpectrum.le_iff_specializes (R := ℂ[X]) P ((z a).left pt)).mp ?_
    intro r hr
    change Polynomial.aeval a r ∈ IsLocalRing.maximalIdeal ℂ
    simp [Polynomial.aeval_def, eval₂_eq_eval_map, ha r hr]
  exact hs.mem_open O.isOpen (h a)

lemma dense_points (S : Set ℂ) (hS : S.Infinite) :
    Dense {P : Spec (CommRingCat.of ℂ[X]) | ∃ a ∈ S, (z a).left pt = P} := by
  refine (PrimeSpectrum.isTopologicalBasis_basic_opens (R := ℂ[X])).dense_iff.mpr ?_
  rintro _ ⟨r, rfl⟩ ⟨P, hP⟩
  have hr : r ≠ 0 := by
    rintro rfl
    exact hP (Ideal.zero_mem _)
  have : ∃ a ∈ S, r.eval a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hr
    exact Polynomial.eq_zero_of_infinite_isRoot r (hS.mono fun a ha => hcon a ha)
  obtain ⟨a, ha, har⟩ := this
  refine ⟨(z a).left pt, ?_, a, ha, rfl⟩
  exact (mem_basic _ r).mpr (by simpa [Polynomial.aeval_def, eval₂_eq_eval_map] using har)

noncomputable def zs (x : ℂ) : SC ⟶ Spec (CommRingCat.of ℂ[X]) :=
  Spec.map (CommRingCat.ofHom ((Polynomial.aeval x : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ))

/-- disjoint union of points -/
noncomputable def pts (S : Set ℂ) (w : ℂ → ℂ) : (∐ fun _ : S => SC) ⟶ Spec (CommRingCat.of ℂ[X]) :=
  Limits.Sigma.desc fun s => zs (w s.1)

lemma pts_dom (S : Set ℂ) (w : ℂ → ℂ) (h : (w '' S).Infinite) : IsDominant (pts S w) := by
  refine ⟨(dense_points _ h).mono ?_⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨(Limits.Sigma.ι (fun _ : S => SC) ⟨s, hs⟩) pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, pts, Limits.Sigma.ι_desc]
  rfl

lemma poly_const (p q : ℂ[X]) (h : ∀ x : ℂ, x ≠ 0 → p.eval x = q.eval x⁻¹) (x y : ℂ) : p.eval x = p.eval y := by
  refine Differentiable.apply_eq_apply_of_bounded p.differentiable ?_ x y
  have h1 : Bornology.IsBounded ((fun x => p.eval x) '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image p.continuous).isBounded
  have h2 : Bornology.IsBounded ((fun x => q.eval x) '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image q.continuous).isBounded
  refine (h1.union h2).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact Or.inl ⟨x, by simpa using hx, rfl⟩
  · push Not at hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
    exact Or.inr ⟨x⁻¹, by simpa using inv_le_one_of_one_le₀ hx.le, (h x hx0).symm⟩

section val
variable {A : Scheme.{0}} (W : A.Opens)

noncomputable def vl {R : CommRingCat.{0}} (c : Spec R ⟶ A) (h : ⊤ ≤ c ⁻¹ᵁ W) : Γ(A, W) ⟶ R :=
  c.appLE W ⊤ h ≫ (Scheme.ΓSpecIso R).hom

lemma vl_comp {R S : CommRingCat.{0}} (c : Spec R ⟶ A) (h : ⊤ ≤ c ⁻¹ᵁ W) (φ : R ⟶ S) (c' : Spec S ⟶ A)
    (hc : c' = Spec.map φ ≫ c) (h' : ⊤ ≤ c' ⁻¹ᵁ W) :
    vl W c' h' = vl W c h ≫ φ := by
  subst hc
  rw [vl, vl, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc]
  congr 1

lemma vl_inj (hW : IsAffineOpen W) {R : CommRingCat.{0}} (c c' : Spec R ⟶ A) (h : ⊤ ≤ c ⁻¹ᵁ W) (h' : ⊤ ≤ c' ⁻¹ᵁ W)
    (e : vl W c h = vl W c' h') : c = c' := by
  have e' : c.appLE W ⊤ h = c'.appLE W ⊤ h' := (cancel_mono (Scheme.ΓSpecIso R).hom).mp e
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec c hW (isAffineOpen_top (Spec R)) h
  have h2 := IsAffineOpen.SpecMap_appLE_fromSpec c' hW (isAffineOpen_top (Spec R)) h'
  rw [e', h2] at h1
  have : IsIso (isAffineOpen_top (Spec R)).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]; infer_instance
  exact ((cancel_epi _).mp h1).symm
end val

section core
variable {A : Over SC} [GrpObj A]

noncomputable def q (a b : ℂ) : sp ℂ ⟶ sp (MvPolynomial (Fin 2) ℂ) := spm (MvPolynomial.aeval ![a, b])

noncomputable def dl (g : sp ℂ[X] ⟶ A) : sp (MvPolynomial (Fin 2) ℂ) ⟶ A :=
  (spm (Polynomial.aeval (MvPolynomial.X 0)) ≫ g) / (spm (Polynomial.aeval (MvPolynomial.X 1)) ≫ g)

lemma q_dl (g : sp ℂ[X] ⟶ A) (a b : ℂ) : q a b ≫ dl g = (z a ≫ g) / (z b ≫ g) := by
  rw [dl, GrpObj.comp_div, q, ← Category.assoc, ← Category.assoc, spm_comp, spm_comp]
  congr 3 <;>
  · ext; simp

lemma cont_q : Continuous fun p : ℂ × ℂ => (q p.1 p.2).left pt := by
  refine (PrimeSpectrum.isTopologicalBasis_basic_opens (R := MvPolynomial (Fin 2) ℂ)).continuous_iff.mpr ?_
  rintro _ ⟨r, rfl⟩
  have : (fun p : ℂ × ℂ => (q p.1 p.2).left pt) ⁻¹' ((PrimeSpectrum.basicOpen r : TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) :
      Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) =
      {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] r ≠ 0} := by
    ext p
    exact (mem_basic _ r).trans (by simp)
  refine (congrArg IsOpen this).mpr ?_
  refine isOpen_ne_fun ?_ continuous_const
  refine (MvPolynomial.continuous_eval r).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma open_D (g : sp ℂ[X] ⟶ A) (W : A.left.Opens) :
    IsOpen {p : ℂ × ℂ | ((z p.1 ≫ g) / (z p.2 ≫ g)).left pt ∈ W} := by
  have := (W.isOpen.preimage (dl g).left.continuous).preimage cont_q
  convert this using 1
  ext p
  rw [Set.mem_ofPred_eq, ← q_dl]
  rfl

theorem core (g₀ g₁ : sp ℂ[X] ⟶ A) (h : ∀ x : ℂ, x ≠ 0 → z x ≫ g₀ = z x⁻¹ ≫ g₁) :
    ∀ᶠ s in 𝓝 (1 : ℂ), z s ≫ g₀ = z 1 ≫ g₀ := by
  let e : A.left := (1 : sp ℂ ⟶ A).left pt
  obtain ⟨_, ⟨W, hW, rfl⟩, heW, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ e) isOpen_univ
  have hD₀ := open_D g₀ W
  have hD₁ := open_D g₁ W
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have E₀ : ∀ᶠ s in 𝓝 (1 : ℂ), ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ((z (s * x) ≫ g₀) / (z x ≫ g₀)).left pt ∈ W := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1 * p.2, p.2)) (1, x) := by fun_prop
    refine hc.eventually (hD₀.mem_nhds ?_)
    simpa using heW
  have E₁ : ∀ᶠ s in 𝓝 (1 : ℂ), ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ((z (s⁻¹ * x) ≫ g₁) / (z x ≫ g₁)).left pt ∈ W := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1⁻¹ * p.2, p.2)) (1, x) := by
      have : ContinuousAt (fun p : ℂ × ℂ => p.1⁻¹) (1, x) :=
        ContinuousAt.inv₀ continuousAt_fst one_ne_zero
      exact (this.mul continuousAt_snd).prodMk continuousAt_snd
    refine hc.eventually (hD₁.mem_nhds ?_)
    simpa using heW
  filter_upwards [E₀, E₁, isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with s h₀ h₁ hs
  let c₀ : sp ℂ[X] ⟶ A := (spm (Polynomial.aeval (C s * X)) ≫ g₀) / g₀
  let c₁ : sp ℂ[X] ⟶ A := (spm (Polynomial.aeval (C s⁻¹ * X)) ≫ g₁) / g₁
  have hc₀ : ∀ x, z x ≫ c₀ = (z (s * x) ≫ g₀) / (z x ≫ g₀) := by
    intro x
    rw [GrpObj.comp_div, ← Category.assoc, z, spm_comp]
    congr 3
    ext; simp
  have hc₁ : ∀ x, z x ≫ c₁ = (z (s⁻¹ * x) ≫ g₁) / (z x ≫ g₁) := by
    intro x
    rw [GrpObj.comp_div, ← Category.assoc, z, spm_comp]
    congr 3
    ext; simp
  have h01 : ∀ x, x ≠ 0 → z x ≫ c₀ = z x⁻¹ ≫ c₁ := by
    intro x hx
    rw [hc₀, hc₁, h x hx, h (s * x) (mul_ne_zero hs hx), mul_inv]
  have M₁' : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, (z x ≫ c₁).left pt ∈ W := by
    intro x hx; rw [hc₁]; exact h₁ x hx
  have M₀' : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, (z x ≫ c₀).left pt ∈ W := by
    intro x hx; rw [hc₀]; exact h₀ x hx
  have inv_ball : ∀ x : ℂ, x ∉ Metric.closedBall (0 : ℂ) 1 → x ≠ 0 ∧ x⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro x hx
    have hx : 1 < ‖x‖ := by simpa using hx
    refine ⟨by rintro rfl; simp at hx; linarith, by simpa using inv_le_one_of_one_le₀ hx.le⟩
  have M₀ : ⊤ ≤ c₀.left ⁻¹ᵁ W := by
    refine (top_of_points _ fun x => ?_).ge
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 1
    · exact M₀' x hx
    · have := inv_ball x hx
      have h3 := M₁' _ this.2
      rw [← h01 x this.1] at h3
      exact h3
  have M₁ : ⊤ ≤ c₁.left ⁻¹ᵁ W := by
    refine (top_of_points _ fun x => ?_).ge
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 1
    · exact M₁' x hx
    · have := inv_ball x hx
      have h3 := M₀' _ this.2
      rw [h01 x⁻¹ (inv_ne_zero this.1), inv_inv] at h3
      exact h3
  have hW0 : ∀ x, ⊤ ≤ (z x ≫ c₀).left ⁻¹ᵁ W := fun x y _ => M₀ (Set.mem_univ ((z x).left y))
  have hW1 : ∀ x, ⊤ ≤ (z x ≫ c₁).left ⁻¹ᵁ W := fun x y _ => M₁ (Set.mem_univ ((z x).left y))
  have v0 : ∀ x r, (vl W (z x ≫ c₀).left (hW0 x)).hom r =
      Polynomial.eval x ((vl W (R := CommRingCat.of ℂ[X]) c₀.left M₀).hom r) := by
    intro x r
    have hh := congrArg (fun φ => φ.hom r) (vl_comp W (R := CommRingCat.of ℂ[X]) c₀.left M₀
      (CommRingCat.ofHom ((Polynomial.aeval x : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ)) (z x ≫ c₀).left rfl (hW0 x))
    refine hh.trans ?_
    simp
  have v1 : ∀ x r, (vl W (z x ≫ c₁).left (hW1 x)).hom r =
      Polynomial.eval x ((vl W (R := CommRingCat.of ℂ[X]) c₁.left M₁).hom r) := by
    intro x r
    have hh := congrArg (fun φ => φ.hom r) (vl_comp W (R := CommRingCat.of ℂ[X]) c₁.left M₁
      (CommRingCat.ofHom ((Polynomial.aeval x : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ)) (z x ≫ c₁).left rfl (hW1 x))
    refine hh.trans ?_
    simp
  have hconst : z 1 ≫ c₀ = z 0 ≫ c₀ := by
    ext1
    apply vl_inj W hW _ _ (hW0 1) (hW0 0)
    ext r
    rw [v0, v0]
    refine poly_const _ ((vl W (R := CommRingCat.of ℂ[X]) c₁.left M₁).hom r) (fun x hx => ?_) _ _
    rw [← v0, ← v1]
    have := h01 x hx
    simp only [this]
  rw [hc₀, hc₀, mul_zero, mul_one, div_self'] at hconst
  exact div_eq_one.mp hconst

end core
end Grp3

end S3

section S4
namespace Fin4
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory HomogeneousLocalization
open PrJ Grp3 OMA.S_mo_336630_c2

lemma X_mem (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) ∈ grading 2 1 := MvPolynomial.isHomogeneous_X _ _
lemma X02_mem : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ grading 2 (1 + 1) :=
  SetLike.mul_mem_graded (X_mem 0) (X_mem 2)

lemma Jm_comp {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) (v : Fin 3 → R)
    (hv : IsUnit (MvPolynomial.aeval v f))
    (w : Fin 3 → S) (hw : IsUnit (MvPolynomial.aeval w f)) (hvw : ∀ i, φ (v i) = w i) :
    Spec.map (CommRingCat.ofHom (φ : R →+* S)) ≫ Jm f hf hd v hv = Jm f hf hd w hw := by
  rw [Jm, Jm, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ev_comp φ hf v hv w hw hvw]

noncomputable def v0 : Fin 3 → Polynomial ℂ := ![1, Polynomial.X ^ 2, Polynomial.X ^ 3]
noncomputable def v1 : Fin 3 → Polynomial ℂ := ![Polynomial.X ^ 3, Polynomial.X, 1]

noncomputable def j0' : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Proj (grading 2) :=
  Jm (MvPolynomial.X 0) (X_mem 0) one_pos v0 (by simp [v0])
noncomputable def j1' : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Proj (grading 2) :=
  Jm (MvPolynomial.X 2) (X_mem 2) one_pos v1 (by simp [v1])

noncomputable def w0 (x : ℂ) : Fin 3 → ℂ := ![1, x ^ 2, x ^ 3]
noncomputable def w1 (x : ℂ) : Fin 3 → ℂ := ![x ^ 3, x, 1]

lemma zs_j0 (x : ℂ) (hx : x ≠ 0) : zs x ≫ j0' =
    Jm (MvPolynomial.X 0 * MvPolynomial.X 2) X02_mem (by norm_num) (w0 x) (by simp [w0, hx]) := by
  rw [zs, j0', Jm_comp _ _ _ _ _ (w0 x) (by simp [w0]) (by intro i; fin_cases i <;> simp [v0, w0])]
  exact (Jm_mul (X_mem 0) one_pos (X_mem 2) (w0 x) _ rfl X02_mem _).symm

lemma zs_j1 (x : ℂ) (hx : x ≠ 0) : zs x ≫ j1' =
    Jm (MvPolynomial.X 0 * MvPolynomial.X 2) X02_mem (by norm_num) (w1 x) (by simp [w1, hx]) := by
  rw [zs, j1', Jm_comp _ _ _ _ _ (w1 x) (by simp [w1]) (by intro i; fin_cases i <;> simp [v1, w1])]
  exact (Jm_mul (X_mem 2) one_pos (X_mem 0) (w1 x) _ (mul_comm _ _) X02_mem _).symm

lemma zs_eq (x : ℂ) (hx : x ≠ 0) : zs x ≫ j0' = zs x⁻¹ ≫ j1' := by
  rw [zs_j0 x hx, zs_j1 _ (inv_ne_zero hx), Jm, Jm]
  rw [ev_smul X02_mem (w1 x⁻¹) (w0 x) (by simp [w1, hx]) (by simp [w0, hx]) (x ^ 3)]
  intro i; fin_cases i <;> simp [w0, w1] <;> field_simp

instance : QuasiCompact j0' := quasiCompact_of_compactSpace _

/-- the cuspidal cubic as a scheme -/
noncomputable abbrev Cu : Scheme.{0} := j0'.image
noncomputable abbrev io : Cu ⟶ Proj (grading 2) := j0'.imageι
noncomputable abbrev j0 : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Cu := j0'.toImage
lemma j0_io : j0 ≫ io = j0' := j0'.toImage_imageι

instance j0_st : IsSchemeTheoreticallyDominant j0 := by
  refine ⟨?_⟩
  let U : (Proj (grading 2)).affineOpens → Cu.affineOpens := fun V => ⟨io ⁻¹ᵁ V.1, V.2.preimage io⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ := (Proj (grading 2)).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (io x)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩
  · intro V
    rw [Scheme.Hom.ker_apply]
    have := j0'.toImage_app_injective (U := V)
    rw [RingHom.injective_iff_ker_eq_bot] at this
    exact this

instance : IsReduced Cu := IsSchemeTheoreticallyDominant.isReduced j0

instance : IsDominant j0 := inferInstance

instance : IrreducibleSpace Cu := by
  have : IrreducibleSpace (Spec (CommRingCat.of (Polynomial ℂ))) := inferInstance
  have h1 := (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of (Polynomial ℂ)))).image j0
    j0.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, j0.denseRange.closure_range] at h2
  exact (irreducibleSpace_def _).mpr h2

instance : IsIntegral Cu := isIntegral_of_irreducibleSpace_of_isReduced _

lemma inf_ne : {x : ℂ | x ≠ 0}.Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl

lemma ker_le : io.ker ≤ j1'.ker := by
  have h0 : io.ker = j0'.ker := Scheme.IdealSheafData.ker_subschemeι _
  rw [h0]
  have h1 : pts {x : ℂ | x ≠ 0} id ≫ j0' = pts {x : ℂ | x ≠ 0} (fun x => x⁻¹) ≫ j1' := by
    refine Limits.Sigma.hom_ext _ _ fun s => ?_
    rw [pts, pts, ← Category.assoc, ← Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
    exact zs_eq s.1 s.2
  have h2 : IsDominant (pts {x : ℂ | x ≠ 0} (fun x => x⁻¹)) := by
    apply pts_dom
    have : (fun x : ℂ => x⁻¹) '' {x : ℂ | x ≠ 0} = {x : ℂ | x ≠ 0} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact inv_ne_zero hx
      · intro hy; exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
    rw [this]; exact inf_ne
  have h3 := IsSchemeTheoreticallyDominant.of_isDominant (pts {x : ℂ | x ≠ 0} (fun x => x⁻¹))
  refine (Scheme.Hom.le_ker_comp (pts {x : ℂ | x ≠ 0} id) j0').trans ?_
  rw [h1, Scheme.Hom.ker_comp, h3.ker_eq_bot, Scheme.IdealSheafData.map_bot]

noncomputable def j1 : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Cu := IsClosedImmersion.lift io j1' ker_le
lemma j1_io : j1 ≫ io = j1' := IsClosedImmersion.lift_fac _ _ _

lemma zs_eq' (x : ℂ) (hx : x ≠ 0) : zs x ≫ j0 = zs x⁻¹ ≫ j1 := by
  rw [← cancel_mono io, Category.assoc, Category.assoc, j0_io, j1_io, zs_eq x hx]

/-! sections -/

lemma vl_away {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) (h) :
    Proj.awayToSection (grading 2) f ≫ vl (Proj.basicOpen (grading 2) f) (Proj.awayι (grading 2) f hf hd) h = 𝟙 _ := by
  have h2 : (Proj.basicOpen (grading 2) f).topIso.inv =
      (Proj.basicOpen (grading 2) f).ι.appLE (Proj.basicOpen (grading 2) f) ⊤ (by simp) := by
    rw [Scheme.Opens.ι_appLE]; rfl
  have h1 : (Proj.basicOpenIsoSpec (grading 2) f hf hd).hom.appLE ⊤ ⊤ le_top = (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (grading 2) f ≫ (Proj.basicOpen (grading 2) f).ι.appLE (Proj.basicOpen (grading 2) f) ⊤ (by simp) := by
    rw [← h2]
    refine Eq.trans ?_ (Proj.basicOpenToSpec_app_top (grading 2) f)
    rw [Proj.basicOpenIsoSpec_hom]
    exact Scheme.Hom.appLE_eq_app _
  have h4 : (Proj.awayι (grading 2) f hf hd).appLE (Proj.basicOpen (grading 2) f) ⊤ h =
      (Proj.basicOpen (grading 2) f).ι.appLE (Proj.basicOpen (grading 2) f) ⊤ (by simp) ≫
        (Proj.basicOpenIsoSpec (grading 2) f hf hd).inv.appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  have h3 : Proj.awayToSection (grading 2) f ≫ (Proj.basicOpen (grading 2) f).ι.appLE (Proj.basicOpen (grading 2) f) ⊤ (by simp) =
      (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenIsoSpec (grading 2) f hf hd).hom.appLE ⊤ ⊤ le_top := by
    rw [h1, Iso.inv_hom_id_assoc]
  have h5 : (Proj.basicOpenIsoSpec (grading 2) f hf hd).hom.appLE ⊤ ⊤ le_top ≫
      (Proj.basicOpenIsoSpec (grading 2) f hf hd).inv.appLE ⊤ ⊤ le_top = 𝟙 _ := by
    refine (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans ?_
    have : ∀ (g : Spec (CommRingCat.of (Away (grading 2) f)) ⟶ Spec (CommRingCat.of (Away (grading 2) f))) (hg : g = 𝟙 _),
        g.appLE ⊤ ⊤ le_top = 𝟙 _ := by
      rintro g rfl
      exact (Scheme.Hom.appLE_eq_app (𝟙 (Spec (CommRingCat.of (Away (grading 2) f)))) (U := ⊤)).trans rfl
    exact this _ (Iso.inv_hom_id _)
  calc _ = (Proj.awayToSection (grading 2) f ≫
        (Proj.basicOpen (grading 2) f).ι.appLE (Proj.basicOpen (grading 2) f) ⊤ (by simp)) ≫
        (Proj.basicOpenIsoSpec (grading 2) f hf hd).inv.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso _).hom := by
        rw [vl, h4]; simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso _).inv ≫ ((Proj.basicOpenIsoSpec (grading 2) f hf hd).hom.appLE ⊤ ⊤ le_top ≫
      (Proj.basicOpenIsoSpec (grading 2) f hf hd).inv.appLE ⊤ ⊤ le_top) ≫ (Scheme.ΓSpecIso _).hom := by
        rw [h3]; simp only [Category.assoc]
    _ = _ := by rw [h5, Category.id_comp, Iso.inv_hom_id]

lemma cover_top : io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0) ⊔ io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 2) = ⊤ := by
  let g : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2
  have hg : g ∈ grading 2 3 := by
    refine Submodule.sub_mem _ ?_ ?_
    · simpa using SetLike.pow_mem_graded 3 (X_mem 1)
    · simpa using SetLike.mul_mem_graded (X_mem 0) (SetLike.pow_mem_graded 2 (X_mem 2))
  have hgv : MvPolynomial.aeval v0 g = 0 := by
    simp [g, v0]; ring
  have h1 : j0' ⁻¹ᵁ Proj.basicOpen (grading 2) g = ⊥ := by
    rw [j0', Jm, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading 2) (X_mem 0) one_pos hg (by norm_num)]
    have h2 := ev_mk (X_mem 0) v0 (by simp [v0]) 3 (g ^ 1) (by
      simpa using SetLike.pow_mem_graded 1 hg)
    have h3 : ev (MvPolynomial.X 0) v0 (by simp [v0]) (Away.isLocalizationElem (X_mem 0) hg) = 0 := by
      have hu : IsUnit (MvPolynomial.aeval v0 (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ)) := by simp [v0]
      exact (IsUnit.mul_left_eq_zero (hu.pow 3)).mp (h2.trans (by rw [map_pow, hgv]; simp))
    ext P
    constructor
    · intro hP
      exact absurd (show ev (MvPolynomial.X 0) v0 (by simp [v0]) (Away.isLocalizationElem (X_mem 0) hg) ∈ P.asIdeal by
        rw [h3]; exact P.asIdeal.zero_mem) hP
    · intro hP; exact hP.elim
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hx' : ¬ (x ∈ io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0)) ∧
      ¬ (x ∈ io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 2)) := by
    rw [← not_or]; exact hx
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∈ (io x).asHomogeneousIdeal := by
    by_contra h; exact hx'.1 h
  have hx2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ (io x).asHomogeneousIdeal := by
    by_contra h; exact hx'.2 h
  have hxg : g ∈ (io x).asHomogeneousIdeal := by
    by_contra h
    obtain ⟨_, hy, ⟨t, rfl⟩⟩ := j0.denseRange.inter_open_nonempty
      (io ⁻¹ᵁ Proj.basicOpen (grading 2) g : Set Cu) (io ⁻¹ᵁ Proj.basicOpen (grading 2) g).isOpen ⟨x, h⟩
    have : t ∈ j0' ⁻¹ᵁ Proj.basicOpen (grading 2) g := by
      rw [← j0_io]; exact hy
    rw [h1] at this
    exact this.elim
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ∈ (io x).asHomogeneousIdeal := by
    have h5 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 3 ∈ (io x).asHomogeneousIdeal.toIdeal := by
      have : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 3 = g + MvPolynomial.X 2 * (MvPolynomial.X 0 * MvPolynomial.X 2) := by
        simp only [g]; ring
      rw [this]
      exact Ideal.add_mem _ hxg (Ideal.mul_mem_right _ _ hx2)
    exact (io x).isPrime.mem_of_pow_mem 3 h5
  have hcov := Proj.iSup_basicOpen_eq_top' (grading 2) (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
    (fun i => ⟨1, X_mem i⟩) (by
      rw [eq_top_iff]
      intro p _
      have hp : p ∈ Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℂ)) := by
        rw [MvPolynomial.adjoin_range_X]; trivial
      induction hp using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap r => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩ : grading 2 0)
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial))
  have hy : io x ∈ (⊤ : (Proj (grading 2)).Opens) := trivial
  rw [← hcov, TopologicalSpace.Opens.mem_iSup] at hy
  obtain ⟨i, hi⟩ := hy
  fin_cases i
  · exact hi hx0
  · exact hi hx1
  · exact hi hx2

end Fin4

end S4

section S5
namespace Fin5
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory HomogeneousLocalization Opposite
open PrJ Grp3 OMA.S_mo_336630_c2
open Fin4

/-- the curve over ℂ -/
noncomputable def Xo : Over SpecC := Over.mk (io ≫ (projectiveSpace 2).hom)

noncomputable def g0 : sp (Polynomial ℂ) ⟶ Xo := Over.homMk j0 (by
  change (j0 ≫ io ≫ Proj.toSpecZero (grading 2) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading 2 0))) :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ SpecC) = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  rw [← Category.assoc, j0_io]
  exact Jm_base (X_mem 0) one_pos v0 _)
noncomputable def g1 : sp (Polynomial ℂ) ⟶ Xo := Over.homMk j1 (by
  change (j1 ≫ io ≫ Proj.toSpecZero (grading 2) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading 2 0))) :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ SpecC) = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  rw [← Category.assoc, j1_io]
  exact Jm_base (X_mem 2) one_pos v1 _)

lemma z_g (x : ℂ) (hx : x ≠ 0) : z x ≫ g0 = z x⁻¹ ≫ g1 := by
  ext1
  exact zs_eq' x hx

noncomputable def e0 : 𝟙_ (Over SpecC) ⟶ sp ℂ := Over.homMk (𝟙 _) (by
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 _
  rw [Category.id_comp]; exact Spec.map_id _)

lemma assoc_aux {C : Type*} [Category C] {a b c d e : C} (i : a ⟶ b) (p : b ⟶ c) (w : a ⟶ c) (h : i ≫ p = w)
    (j : c ⟶ d) (F G : d ⟶ e) (hh : w ≫ j ≫ F = w ≫ j ≫ G) : i ≫ (p ≫ j) ≫ F = i ≫ (p ≫ j) ≫ G := by
  subst h
  simpa only [Category.assoc] using hh

theorem const (A : Over SpecC) [GrpObj A] (hA : IsAbelianVariety A) (f : Xo ⟶ A) : IsConstant f := by
  have hp := hA.proper
  have hc := core (g0 ≫ f) (g1 ≫ f) (fun x hx => by rw [← Category.assoc, ← Category.assoc, z_g x hx])
  let S : Set ℂ := {s | z s ≫ g0 ≫ f = z 1 ≫ g0 ≫ f}
  have hS : S.Infinite := infinite_of_mem_nhds 1 hc
  refine ⟨e0 ≫ z 1 ≫ g0 ≫ f, ?_⟩
  ext1
  have hd : IsDominant (pts S id) := pts_dom S id (by rwa [Set.image_id])
  have hred : IsReduced Xo.left := inferInstanceAs (IsReduced Cu)
  have hd2 : IsDominant (pts S id ≫ j0) := inferInstance
  refine ext_of_isDominant_of_isSeparated (X := Cu) (f := f.left) (g := (toUnit Xo ≫ e0 ≫ z 1 ≫ g0 ≫ f).left)
    A.hom ?_ (pts S id ≫ j0) ?_
  · exact (Over.w f).trans (Over.w (toUnit Xo ≫ e0 ≫ z 1 ≫ g0 ≫ f)).symm
  · refine Limits.Sigma.hom_ext _ _ fun s => ?_
    have h4 : Limits.Sigma.ι (fun _ : S => SC) s ≫ pts S id = zs s.1 := by
      rw [pts, Limits.Sigma.ι_desc]; rfl
    have h1 : z s.1 ≫ g0 ≫ f = z s.1 ≫ g0 ≫ toUnit Xo ≫ e0 ≫ z 1 ≫ g0 ≫ f := by
      have h2 : z s.1 ≫ g0 ≫ toUnit Xo ≫ e0 = 𝟙 _ := Subsingleton.elim _ _
      have h3 : z s.1 ≫ g0 ≫ toUnit Xo ≫ e0 ≫ z 1 ≫ g0 ≫ f =
          (z s.1 ≫ g0 ≫ toUnit Xo ≫ e0) ≫ z 1 ≫ g0 ≫ f := by simp only [Category.assoc]
      rw [h3, h2, Category.id_comp]
      exact s.2
    exact assoc_aux _ _ _ h4 _ _ _ (congrArg (fun m => m.left) h1)

/-! cohomology -/

lemma vl_res {A : Scheme.{0}} {W W' : A.Opens} (i : W' ≤ W) {R : CommRingCat.{0}} (c : Spec R ⟶ A) (h' : ⊤ ≤ c ⁻¹ᵁ W')
    (h : ⊤ ≤ c ⁻¹ᵁ W) : A.presheaf.map (homOfLE i).op ≫ vl W' c h' = vl W c h := by
  rw [vl, vl, ← Category.assoc, Scheme.Hom.map_appLE]

noncomputable abbrev U0 : Cu.Opens := io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0)
noncomputable abbrev U2 : Cu.Opens := io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 2)

lemma away_land {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d) (hd : 0 < d) :
    ⊤ ≤ Proj.awayι (grading 2) f hf hd ⁻¹ᵁ Proj.basicOpen (grading 2) f := by
  intro x _
  have : Proj.awayι (grading 2) f hf hd x ∈ (Proj.awayι (grading 2) f hf hd).opensRange := ⟨_, rfl⟩
  rw [Proj.opensRange_awayι] at this
  exact this

lemma Jm_land {R : Type} [CommRing R] [Algebra ℂ R] {f : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hf : f ∈ grading 2 d)
    (hd : 0 < d) (v : Fin 3 → R) (hv : IsUnit (MvPolynomial.aeval v f)) :
    ⊤ ≤ Jm f hf hd v hv ⁻¹ᵁ Proj.basicOpen (grading 2) f := by
  intro x _
  have : Proj.awayι (grading 2) f hf hd (Spec.map (CommRingCat.ofHom (ev f v hv)) x) ∈
      (Proj.awayι (grading 2) f hf hd).opensRange := ⟨_, rfl⟩
  rw [Proj.opensRange_awayι] at this
  exact this

lemma land0 : ⊤ ≤ j0 ⁻¹ᵁ U0 := by
  have h : ⊤ ≤ j0' ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0) :=
    Jm_land (X_mem 0) one_pos v0 (by simp [v0])
  rw [← j0_io, Scheme.Hom.comp_preimage] at h
  exact h
lemma land1 : ⊤ ≤ j1 ⁻¹ᵁ U2 := by
  have h : ⊤ ≤ j1' ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 2) :=
    Jm_land (X_mem 2) one_pos v1 (by simp [v1])
  rw [← j1_io, Scheme.Hom.comp_preimage] at h
  exact h

lemma cusp (a : Γ(Cu, U0)) : ((vl U0 j0 land0).hom a : Polynomial ℂ).coeff 1 = 0 := by
  let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X ^ 2}
  let φ : Polynomial ℂ →ₐ[ℂ] (Polynomial ℂ ⧸ I) := Ideal.Quotient.mkₐ ℂ I
  let φ₀ : Polynomial ℂ →ₐ[ℂ] (Polynomial ℂ ⧸ I) := (Algebra.ofId ℂ _).comp (Polynomial.aeval 0)
  have hX2 : φ (Polynomial.X ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hX3 : φ (Polynomial.X ^ 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by norm_num)))
  have h1 : Spec.map (CommRingCat.ofHom (φ : Polynomial ℂ →+* Polynomial ℂ ⧸ I)) ≫ j0 =
      Spec.map (CommRingCat.ofHom (φ₀ : Polynomial ℂ →+* Polynomial ℂ ⧸ I)) ≫ j0 := by
    rw [← cancel_mono io, Category.assoc, Category.assoc, j0_io, j0',
      Jm_comp φ _ _ _ _ ![1, 0, 0] (by simp) (by
        intro i; fin_cases i
        · exact map_one φ
        · exact hX2
        · exact hX3),
      Jm_comp φ₀ _ _ _ _ ![1, 0, 0] (by simp) (by
        intro i; fin_cases i <;> simp [v0, φ₀])]
  have hl : ⊤ ≤ (Spec.map (CommRingCat.ofHom (φ : Polynomial ℂ →+* Polynomial ℂ ⧸ I)) ≫ j0) ⁻¹ᵁ U0 :=
    fun y _ => land0 (Set.mem_univ _)
  have h2 := vl_comp U0 j0 land0 (CommRingCat.ofHom (φ : Polynomial ℂ →+* Polynomial ℂ ⧸ I)) _ rfl hl
  have h3 := vl_comp U0 j0 land0 (CommRingCat.ofHom (φ₀ : Polynomial ℂ →+* Polynomial ℂ ⧸ I)) _ h1 hl
  have h4 := congrArg (fun m => m.hom a) (h2.symm.trans h3)
  set p : Polynomial ℂ := (vl U0 j0 land0).hom a with hp
  have h5 : φ p = φ₀ p := h4
  have h6 : φ₀ p = φ (Polynomial.C (p.eval 0)) := by
    change algebraMap ℂ (Polynomial ℂ ⧸ I) (Polynomial.aeval (0 : ℂ) p) = _
    rw [Polynomial.coe_aeval_eq_eval]
    rfl
  rw [h6] at h5
  have h7 : p - Polynomial.C (p.eval 0) ∈ I := Ideal.Quotient.eq.mp h5
  have h8 := Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp h7) 1 (by norm_num)
  simpa [Polynomial.coeff_C] using h8

/-- the section x₁²/(x₀x₂) on the plane -/
noncomputable def hP : Γ(Proj (grading 2), Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)) :=
  (Proj.awayToSection (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)).hom
    (Away.mk (grading 2) X02_mem 1 (MvPolynomial.X 1 ^ 2) (by simpa using SetLike.pow_mem_graded 2 (X_mem 1)))

lemma hP_val (x : ℂ) (hx : x ≠ 0) (h) :
    (vl (Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)) (zs x ≫ j0') h).hom hP = x := by
  have h1 := vl_comp (Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2))
    (Proj.awayι (grading 2) _ X02_mem (by norm_num)) (away_land X02_mem (by norm_num))
    (CommRingCat.ofHom (ev _ (w0 x) (by simp [w0, hx]))) (zs x ≫ j0') (zs_j0 x hx) h
  have h2 := congrArg (fun m => m.hom hP) h1
  refine h2.trans ?_
  have h3 := vl_away X02_mem (by norm_num) (away_land X02_mem (by norm_num))
  have h4 := congrArg (fun m => m.hom (Away.mk (grading 2) X02_mem 1 (MvPolynomial.X 1 ^ 2) (by simpa using SetLike.pow_mem_graded 2 (X_mem 1)))) h3
  have h5 := ev_mk X02_mem (w0 x) (by simp [w0, hx]) 1 (MvPolynomial.X 1 ^ 2) (by simpa using SetLike.pow_mem_graded 2 (X_mem 1))
  have h6 : ev _ (w0 x) (by simp [w0, hx]) (Away.mk (grading 2) X02_mem 1 (MvPolynomial.X 1 ^ 2) (by simpa using SetLike.pow_mem_graded 2 (X_mem 1))) = x := by
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
    apply mul_right_cancel₀ hx3
    refine Eq.trans ?_ (h5.trans ?_)
    · simp [w0]
    · simp [w0]; ring
  exact (congrArg (ev _ (w0 x) (by simp [w0, hx])) h4).trans h6

theorem H1_nontriv : Nontrivial (H1 Xo.left) := by
  by_contra hcon
  rw [not_nontrivial_iff_subsingleton] at hcon
  have hle : U0 ⊓ U2 ≤ io ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2) := by
    rw [Proj.basicOpen_mul]; exact le_rfl
  let s : Γ(Cu, U0 ⊓ U2) := (io.appLE _ (U0 ⊓ U2) hle).hom hP
  obtain ⟨a, b, hab⟩ := Coh.cech (structureSheafAb Cu) U0 U2 cover_top hcon s
  change Γ(Cu, U0) at a
  change Γ(Cu, U2) at b
  have hab' : s = (Cu.presheaf.map (homOfLE inf_le_left : U0 ⊓ U2 ⟶ U0).op).hom a -
      (Cu.presheaf.map (homOfLE inf_le_right : U0 ⊓ U2 ⟶ U2).op).hom b := hab
  let p : Polynomial ℂ := (vl U0 j0 land0).hom a
  let q' : Polynomial ℂ := (vl U2 j1 land1).hom b
  have key : ∀ x : ℂ, x ≠ 0 → (p - Polynomial.X).eval x = q'.eval x⁻¹ := by
    intro x hx
    have l0 : ⊤ ≤ (zs x ≫ j0) ⁻¹ᵁ U0 := fun y _ => land0 (Set.mem_univ _)
    have l2 : ⊤ ≤ (zs x ≫ j0) ⁻¹ᵁ U2 := by
      rw [zs_eq' x hx]; exact fun y _ => land1 (Set.mem_univ _)
    have l : ⊤ ≤ (zs x ≫ j0) ⁻¹ᵁ (U0 ⊓ U2) := fun y hy => ⟨l0 hy, l2 hy⟩
    have e1 := congrArg (vl (U0 ⊓ U2) (zs x ≫ j0) l).hom hab'
    rw [map_sub] at e1
    have e2 := congrArg (fun m => m.hom a) (vl_res inf_le_left (zs x ≫ j0) l l0)
    have e3 := congrArg (fun m => m.hom b) (vl_res inf_le_right (zs x ≫ j0) l l2)
    have e4 := congrArg (fun m => m.hom a) (vl_comp U0 j0 land0
      (CommRingCat.ofHom ((Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] ℂ) : Polynomial ℂ →+* ℂ)) _ rfl l0)
    have e5 := congrArg (fun m => m.hom b) (vl_comp U2 j1 land1
      (CommRingCat.ofHom ((Polynomial.aeval x⁻¹ : Polynomial ℂ →ₐ[ℂ] ℂ) : Polynomial ℂ →+* ℂ)) _ (zs_eq' x hx) l2)
    have e6 : (vl (U0 ⊓ U2) (zs x ≫ j0) l).hom s = x := by
      have l' : ⊤ ≤ (zs x ≫ j0') ⁻¹ᵁ Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2) := by
        rw [← j0_io]; exact fun y hy => hle (l hy)
      refine Eq.trans ?_ (hP_val x hx l')
      have : io.appLE _ (U0 ⊓ U2) hle ≫ vl (U0 ⊓ U2) (zs x ≫ j0) l =
          vl (Proj.basicOpen (grading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)) (zs x ≫ j0') l' := by
        rw [vl, vl, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
        congr 2
        rw [Category.assoc, j0_io]
      exact congrArg (fun m => m.hom hP) this
    have e7 : (vl U0 (zs x ≫ j0) l0).hom a = p.eval x := e4.trans (by
      change Polynomial.aeval x p = _
      rw [Polynomial.coe_aeval_eq_eval])
    have e8 : (vl U2 (zs x ≫ j0) l2).hom b = q'.eval x⁻¹ := e5.trans (by
      change Polynomial.aeval x⁻¹ q' = _
      rw [Polynomial.coe_aeval_eq_eval])
    have e9 : x = p.eval x - q'.eval x⁻¹ := by
      rw [← e7, ← e8]
      exact e6.symm.trans (e1.trans (congrArg₂ (· - ·) e2 e3))
    rw [Polynomial.eval_sub, Polynomial.eval_X]
    linear_combination -e9
  have hc := fun x => poly_const _ _ key x 0
  have hpC : p - Polynomial.X = Polynomial.C ((p - Polynomial.X).eval 0) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_C]; exact hc x
  have h1 := congrArg (fun r => Polynomial.coeff r 1) hpC
  have h2 : p.coeff 1 = 0 := cusp a
  simp [Polynomial.coeff_C, h2] at h1

/-! Albanese -/

lemma unit_ab : IsAbelianVariety (𝟙_ (Over SpecC)) where
  proper := by
    change IsProper (𝟙 _); infer_instance
  geometricallyIntegral := by
    change GeometricallyIntegral (𝟙 _)
    rw [geometricallyIntegral_iff]
    intro K _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd) (IsLocalRing.closedPoint K)⟩
    exact isIntegral_of_isOpenImmersion snd

lemma alb : IsAlbanese (toUnit Xo) where
  isAbelianVariety := unit_ab
  universal := by
    intro B _ hB b
    obtain ⟨y, hy⟩ := const B hB b
    refine ⟨y, hy.symm, fun y' hy' => ?_⟩
    have h1 : toUnit Xo ≫ y' = toUnit Xo ≫ y := hy'.trans hy
    have h2 : (e0 ≫ z 1 ≫ g0) ≫ toUnit Xo = 𝟙 _ := toUnit_unique _ _
    have h3 : (e0 ≫ z 1 ≫ g0) ≫ toUnit Xo ≫ y' = (e0 ≫ z 1 ≫ g0) ≫ toUnit Xo ≫ y :=
      congrArg (fun m => (e0 ≫ z 1 ≫ g0) ≫ m) h1
    have h4 : ∀ m : 𝟙_ (Over SpecC) ⟶ B, m = (e0 ≫ z 1 ≫ g0) ≫ toUnit Xo ≫ m := fun m => by
      rw [← Category.assoc (e0 ≫ z 1 ≫ g0) (toUnit Xo) m, h2, Category.id_comp]
    exact (h4 y').trans (h3.trans (h4 y).symm)

lemma dim (A : Over SpecC) [GrpObj A] (a : Xo ⟶ A) (ha : IsAlbanese a) : topologicalKrullDim A.left = 0 := by
  obtain ⟨y, hy⟩ := const A ha.isAbelianVariety a
  have h1 : 𝟙 A = toUnit A ≫ y := by
    refine (ha.universal A ha.isAbelianVariety a).unique (Category.comp_id a) ?_
    rw [← Category.assoc, toUnit_unique (a ≫ toUnit A) (toUnit Xo), ← hy]
  have h2 : ∀ x : A.left, x = y.left ((toUnit A).left x) := by
    intro x
    have := congrArg (fun m : A ⟶ A => m.left x) h1
    exact this
  have hsub : Subsingleton (𝟙_ (Over SpecC)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : Subsingleton A.left := ⟨fun x x' => by rw [h2 x, h2 x']; congr 1; exact Subsingleton.elim _ _⟩
  have : Nonempty A.left := ⟨y.left (pt : SpecC)⟩
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology A.left) ?_
  have : Nonempty (TopologicalSpace.IrreducibleCloseds A.left) :=
    ⟨⟨closure {y.left (pt : SpecC)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

end Fin5

theorem OMA.solution : type_of% @OMA.S_mo_336630_c2.main := by
  refine ⟨Fin5.Xo, ⟨2, CategoryTheory.Over.homMk Fin4.io, ?_⟩, ?_, Fin5.H1_nontriv, ?_, ?_, ?_⟩
  · change AlgebraicGeometry.IsClosedImmersion Fin4.io
    infer_instance
  · change AlgebraicGeometry.IsIntegral Fin4.Cu
    infer_instance
  · intro A _ hA f
    exact Fin5.const A hA f
  · exact ⟨_, inferInstance, _, Fin5.alb⟩
  · intro A _ a ha
    exact Fin5.dim A a ha

end S5

