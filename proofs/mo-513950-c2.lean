import OMAStatements.S_mo_513950_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OMA.S_mo_513950_c2
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N] [IsCentralScalar B N]
  [Module A N] [IsScalarTower A B N]
  {X Y X' Y' : Scheme.{0}}

private lemma zero_change (l : M →ₗ[A] N) :
    zeroSection B N ≫ change (B := B) l =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ zeroSection A M := by
  unfold zeroSection change
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private lemma change_retract (l : M →ₗ[A] N) :
    change (B := B) l ≫ retract A M =
      retract B N ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  unfold retract change
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  · rfl
  · exact l.map_zero

private lemma section_retract (B N : Type) [CommRing B] [AddCommGroup N] [Module B N]
    [Module Bᵐᵒᵖ N] [IsCentralScalar B N] :
    zeroSection B N ≫ retract B N = 𝟙 _ := by
  unfold zeroSection retract
  rw [← Spec.map_comp, ← Spec.map_id]
  rfl

private lemma change_comp {L : Type} [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L]
    [IsCentralScalar B L] [Module A L] [IsScalarTower A B L]
    (j : M →ₗ[A] N) (k : N →ₗ[B] L) :
    change (B := B) k ≫ change (B := B) j =
      change (B := B) ((k.restrictScalars A).comp j) := by
  unfold change
  rw [← Spec.map_comp]
  rfl

private lemma self_map (B : Type) [CommRing B] :
    Spec.map (CommRingCat.ofHom (algebraMap B B)) = 𝟙 _ :=
  Spec.map_id _

variable {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
  {x : Spec (.of A) ⟶ X} {z : Spec (.of B) ⟶ X'}
  {u : Spec (.of (TrivSqZeroExt A M)) ⟶ X} {v : Spec (.of (TrivSqZeroExt B N)) ⟶ X'}

/-- 投影的平方零提升由笛卡尔方块唯一确定。 -/
private lemma comparison (sq : IsPullback p q f g)
    (hx : z ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x)
    (hu : IsCotangent f x u) (hv : IsCotangent q z v) :
    ∃! j : M →ₗ[A] N, change (B := B) j ≫ u = v ≫ p := by
  apply hu.2.2 B N
  · rw [← Category.assoc, hv.1, hx]
  · rw [Category.assoc, sq.w, ← Category.assoc, hv.2.1]
    simp only [Category.assoc, ← sq.w, ← Category.assoc z p, hx]

private lemma detect {L : Type} [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L]
    [IsCentralScalar B L] [Module A L] [IsScalarTower A B L]
    (hu : IsCotangent f x u) (a b : M →ₗ[A] L) :
    change (B := B) a ≫ u = change (B := B) b ≫ u ↔ a = b := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  exact (hu.2.2 B L (change (B := B) b ≫ u)
    (by rw [← Category.assoc, zero_change, Category.assoc, hu.1])
    (by rw [Category.assoc, hu.2.1, ← Category.assoc, change_retract, Category.assoc])).unique e rfl

/-- 对任意系数模比较两个提升问题，从而得到余切模的基变换。 -/
private lemma baseChange (sq : IsPullback p q f g)
    (hx : z ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x)
    (hu : IsCotangent f x u) (hv : IsCotangent q z v)
    (j : M →ₗ[A] N) (hj : change (B := B) j ≫ u = v ≫ p) :
    IsBaseChange B j := by
  apply IsBaseChange.of_lift_unique
  intro L _ _ _ _ l
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup B
  let : Module Bᵐᵒᵖ L := Module.compHom L (RingEquiv.toOpposite B).symm.toRingHom
  let : IsCentralScalar B L := ⟨fun _ _ => rfl⟩
  have hw : (change (B := B) l ≫ u) ≫ f = (retract B L ≫ z ≫ q) ≫ g := by
    rw [Category.assoc, hu.2.1, ← Category.assoc, change_retract, Category.assoc, Category.assoc,
      Category.assoc, ← sq.w, ← Category.assoc z p, hx, Category.assoc]
  obtain ⟨t, ht, ht'⟩ := sq.exists_lift _ _ hw
  have ht0 : zeroSection B L ≫ t = z := by
    apply sq.hom_ext
    · rw [Category.assoc, ht, ← Category.assoc, zero_change, Category.assoc, hu.1, hx]
    · rw [Category.assoc, ht', ← Category.assoc, section_retract, Category.id_comp]
  obtain ⟨k, hk, huniq⟩ := hv.2.2 B L t
    (by rw [self_map, Category.id_comp, ht0])
    (by rw [self_map, Category.id_comp, ht'])
  refine ⟨k, ?_, ?_⟩
  · apply (detect (B := B) hu _ _).mp
    rw [← change_comp, Category.assoc, hj, ← Category.assoc, hk, ht]
  · intro k' he
    apply huniq
    apply sq.hom_ext
    · rw [Category.assoc, ← hj, ← Category.assoc, change_comp, he, ht]
    · rw [Category.assoc, hv.2.1, ← Category.assoc, change_retract, Category.assoc, self_map, Category.id_comp, ht']


section Dual

variable {P : Type} [AddCommGroup P] [Module A P]

private abbrev homChange (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :=
  IsBaseChange.linearMapRightBaseChangeHom B M (Algebra.linearMap A B)

omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] in
private lemma natural (r : P →ₗ[A] M) (w : B ⊗[A] Module.Dual A M) :
    homChange A B P (r.dualMap.baseChange B w) = (homChange A B M w).comp r := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b t => rw [LinearMap.baseChange_tmul]; rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, LinearMap.add_comp]

/-- 有限投射模是有限自由模的直和因子，利用自然性把对偶的基变换降到自由情形。 -/
private lemma dual_bijective (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    Function.Bijective (dualPull A B M) := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r (LinearMap.id : M →ₗ[A] M) hr
  have free : Function.Bijective (homChange A B (Fin n → A)) :=
    (IsBaseChange.linearMapRightBaseChangeEquiv (Fin n → A)
      (IsBaseChange.linearMap A B)).bijective
  have split (w : B ⊗[A] Module.Dual A M) :
      s.dualMap.baseChange B (r.dualMap.baseChange B w) = w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul b t =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      change b ⊗ₜ[A] ((t.comp r).comp s) = _
      rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]
  suffices h : Function.Bijective (homChange A B M) from
    (LinearMap.liftBaseChangeEquiv B).bijective.comp h
  constructor
  · intro w w' h
    have he : r.dualMap.baseChange B w = r.dualMap.baseChange B w' :=
      free.1 (by rw [natural, natural, h])
    exact (split w).symm.trans ((congrArg (s.dualMap.baseChange B) he).trans (split w'))
  · intro l
    obtain ⟨w, hw⟩ := free.2 (l.comp r)
    exact ⟨s.dualMap.baseChange B w, by rw [natural, hw, LinearMap.comp_assoc, hs, LinearMap.comp_id]⟩

end Dual

private lemma differential (hu : IsCotangent f x u)
    (j : M →ₗ[A] N) (hj : change (B := B) j ≫ u = v ≫ p)
    (h : IsBaseChange B j) [Module.Finite A M] [Module.Projective A M] :
    ∃ dp : Module.Dual B N ≃ₗ[B] (B ⊗[A] Module.Dual A M),
      (∀ θ, dualPull A B M (dp θ) = h.equiv.dualMap θ) ∧
      ∀ θ w, dp θ = w ↔
        change (B := B) θ ≫ v ≫ p =
          change (B := B) (((dualPull A B M w).restrictScalars A).comp
            (TensorProduct.mk A B M 1)) ≫ u := by
  let e := LinearEquiv.ofBijective (dualPull A B M) (dual_bijective A B M)
  refine ⟨h.equiv.dualMap.trans e.symm, fun θ => e.apply_symm_apply _, ?_⟩
  intro θ w
  rw [← hj, ← Category.assoc, change_comp, detect hu, LinearEquiv.trans_apply,
    e.symm_apply_eq]
  let E : (M →ₗ[A] B) ≃ₗ[B] Module.Dual B (B ⊗[A] M) := LinearMap.liftBaseChangeEquiv B
  rw [← E.symm.injective.eq_iff]
  have eq : E.symm (h.equiv.dualMap θ) = (θ.restrictScalars A).comp j := by
    ext m
    change θ (h.equiv (1 ⊗ₜ[A] m)) = θ (j m)
    rw [h.equiv_tmul, one_smul]
  rw [eq]
  rfl


section Failure

open scoped DualNumber
open KaehlerDifferential
private abbrev Dℤ := DualNumber ℤ

/-- 对 ℤ 上的切向量，ε² = 0 强制 ε·θ(dε) = 0。 -/
private lemma annihilation (θ : Module.Dual Dℤ Ω[Dℤ⁄ℤ]) :
    (ε : Dℤ) * θ (D ℤ Dℤ ε) = 0 := by
  let δ := KaehlerDifferential.linearMapEquivDerivation ℤ Dℤ θ
  have h := δ.leibniz (ε : Dℤ) ε
  rw [DualNumber.eps_mul_eps, map_zero, smul_eq_mul] at h
  change (ε : Dℤ) * δ ε = 0
  apply TrivSqZeroExt.ext
  · simp
  · have h' := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_add] at h'
    rw [TrivSqZeroExt.snd_zero]
    omega

/-- 在特征二中取 ε 的系数给出一个新的导子。 -/
private lemma extra (B : Type) [CommRing B] [Algebra Dℤ B] (h₂ : (2 : B) = 0) :
    ∃ d : Derivation ℤ Dℤ B, d ε = 1 := by
  have expand (x : Dℤ) : algebraMap Dℤ B x =
      (x.fst : B) + (x.snd : B) * algebraMap Dℤ B ε := by
    have hx : (x.fst : Dℤ) + (x.snd : Dℤ) * ε = x := by
      apply TrivSqZeroExt.ext <;> simp
    conv_lhs => rw [← hx]
    rw [map_add, map_mul, map_intCast, map_intCast]
  let d := (Algebra.linearMap ℤ B).comp (TrivSqZeroExt.sndHom ℤ ℤ)
  have dh (x : Dℤ) : d x = (x.snd : B) := by simp [d]
  refine ⟨Derivation.mk' d ?_, ?_⟩
  · intro x y
    rw [dh, dh, dh, DualNumber.snd_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Algebra.smul_def, Algebra.smul_def, expand x, expand y]
    linear_combination - (x.snd : B) * (y.snd : B) * algebraMap Dℤ B ε * h₂
  · change d ε = 1
    rw [dh, DualNumber.snd_eps, Int.cast_one]

private lemma failure (B : Type) [CommRing B] [Algebra Dℤ B]
    (h₂ : (2 : B) = 0) (hne : algebraMap Dℤ B ε ≠ 0) :
    ¬ Function.Surjective (dualPull Dℤ B Ω[Dℤ⁄ℤ]) := by
  have hz (w : B ⊗[Dℤ] Module.Dual Dℤ Ω[Dℤ⁄ℤ]) :
      algebraMap Dℤ B ε * homChange Dℤ B Ω[Dℤ⁄ℤ] w (D ℤ Dℤ ε) = 0 := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, mul_add, ha, hb, add_zero]
    | tmul b θ =>
      change algebraMap Dℤ B ε * (b * algebraMap Dℤ B (θ (D ℤ Dℤ ε))) = 0
      rw [mul_left_comm, ← map_mul, annihilation, map_zero, mul_zero]
  obtain ⟨d, hd⟩ := extra B h₂
  intro surj
  obtain ⟨w, hw⟩ := surj (d.liftKaehlerDifferential.liftBaseChange B)
  have he : homChange Dℤ B Ω[Dℤ⁄ℤ] w = d.liftKaehlerDifferential :=
    (LinearMap.liftBaseChangeEquiv B).injective hw
  have hn := hz w
  rw [he, Derivation.liftKaehlerDifferential_comp_D, hd, mul_one] at hn
  exact hne hn

private abbrev F₂ := ZMod 2
private abbrev C₂ := (F₂ ⊗[ℤ] Dℤ)

private lemma example_failure :
    letI : Algebra Dℤ C₂ := Algebra.TensorProduct.rightAlgebra
    ¬ Function.Surjective
       ((tensorKaehlerEquiv ℤ F₂ Dℤ C₂).symm.dualMap.toLinearMap.comp
         (dualPull Dℤ C₂ Ω[Dℤ⁄ℤ])) := by
  let : Algebra Dℤ C₂ := Algebra.TensorProduct.rightAlgebra
  have h₂ : (2 : C₂) = 0 := by
    have h : (2 : F₂) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F₂ C₂) h
  have hne : algebraMap Dℤ C₂ ε ≠ 0 := by
    let l := ((Algebra.linearMap ℤ F₂).comp (TrivSqZeroExt.sndHom ℤ ℤ)).liftBaseChange F₂
    intro h
    have e := congrArg l h
    rw [Algebra.TensorProduct.right_algebraMap_apply, LinearMap.liftBaseChange_one_tmul,
      map_zero] at e
    simp at e
  intro surj
  apply failure C₂ h₂ hne
  intro θ
  let e := (tensorKaehlerEquiv ℤ F₂ Dℤ C₂).symm.dualMap
  obtain ⟨w, hw⟩ := surj (e θ)
  exact ⟨w, e.injective hw⟩

end Failure

end
end OMA.S_mo_513950_c2

open OMA.S_mo_513950_c2

theorem OMA.solution : type_of% @OMA.S_mo_513950_c2.main := by
  refine ⟨?_, example_failure⟩
  intro X Y X' Y' p q f g sq A B _ _ _ x z hx M N _ _ _ _ _ _ _ _ _ _ u v hu hv
  obtain ⟨j, hj, hj'⟩ := comparison sq hx hu hv
  have h := baseChange sq hx hu hv j hj
  refine ⟨j, ⟨hj, h, ?_⟩, fun k hk => hj' k hk.1⟩
  intro hfin hproj
  exact differential hu j hj h

