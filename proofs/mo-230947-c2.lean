import OMAStatements.S_mo_230947_c2
import Mathlib

namespace BottSamelson230947

open OMA.S_mo_230947_c2 CategoryTheory Opposite Simplicial

/-! ### Units of a free algebra -/

section units
variable {S : Type}

/-- Grade the free algebra by word length. -/
noncomputable def gr : FreeAlgebra ℤ S →ₐ[ℤ] Polynomial (FreeAlgebra ℤ S) :=
  FreeAlgebra.lift ℤ fun s => Polynomial.C (FreeAlgebra.ι ℤ s) * Polynomial.X

noncomputable def evOne : Polynomial (FreeAlgebra ℤ S) →+* FreeAlgebra ℤ S :=
  Polynomial.eval₂RingHom' (RingHom.id _) 1 fun a => Commute.one_right a

lemma evOne_gr (a : FreeAlgebra ℤ S) : evOne (gr a) = a := by
  have : (evOne.toIntAlgHom.comp gr : FreeAlgebra ℤ S →ₐ[ℤ] FreeAlgebra ℤ S) = AlgHom.id ℤ _ := by
    apply FreeAlgebra.hom_ext
    funext s
    change evOne (gr (FreeAlgebra.ι ℤ s)) = FreeAlgebra.ι ℤ s
    simp [gr, evOne]
  exact DFunLike.congr_fun this a

lemma coeff_gr (a : FreeAlgebra ℤ S) :
    (gr a).coeff 0 = algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) a) := by
  have : (Polynomial.constantCoeff.toIntAlgHom.comp gr : FreeAlgebra ℤ S →ₐ[ℤ] FreeAlgebra ℤ S) =
      (Algebra.ofId ℤ _).comp (FreeAlgebra.lift ℤ fun _ => (0 : ℤ)) := by
    apply FreeAlgebra.hom_ext
    funext s
    change Polynomial.constantCoeff (gr (FreeAlgebra.ι ℤ s)) =
      algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) (FreeAlgebra.ι ℤ s))
    simp [gr]
  exact DFunLike.congr_fun this a

lemma unit_free {u : FreeAlgebra ℤ S} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h1 : (gr u).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hu.map gr)
  have h2 := Polynomial.eq_C_of_natDegree_eq_zero h1
  have h3 : u = algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) u) := by
    rw [← coeff_gr]
    conv_lhs => rw [← evOne_gr u, h2]
    simp [evOne]
  have h4 : IsUnit (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) u) := hu.map _
  rcases Int.isUnit_iff.1 h4 with h | h
  · left; rw [h3, h, map_one]
  · right; rw [h3, h, map_neg, map_one]

end units

/-! ### Milnor's construction is free on the non-base points -/

/-- The points of `P` other than the base point. -/
abbrev S (P : Pointed.{0}) : Type := {x : P.X // x ≠ P.point}

lemma gen_point (P : Pointed.{0}) : gen P P.point = 1 := PresentedGroup.one_of_mem rfl

open Classical in
noncomputable def toFree (P : Pointed.{0}) : F P →* FreeGroup (S P) :=
  PresentedGroup.toGroup (f := fun x => if h : x = P.point then 1 else FreeGroup.of ⟨x, h⟩) (by
    rintro _ rfl
    simp)

lemma toFree_gen {P : Pointed.{0}} (s : S P) : toFree P (gen P s) = FreeGroup.of s := by
  unfold toFree gen
  rw [PresentedGroup.toGroup.of]
  simp [s.2]

def ofFree (P : Pointed.{0}) : FreeGroup (S P) →* F P := FreeGroup.lift fun s => gen P s

lemma ofFree_toFree (P : Pointed.{0}) : (ofFree P).comp (toFree P) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  by_cases h : x = P.point
  · subst h
    change ofFree P (toFree P (gen P P.point)) = gen P P.point
    rw [gen_point, map_one, map_one]
  · change ofFree P (toFree P (gen P (⟨x, h⟩ : S P))) = gen P x
    rw [toFree_gen]; simp [ofFree]

lemma toFree_ofFree (P : Pointed.{0}) : (toFree P).comp (ofFree P) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro s
  simp [ofFree, toFree_gen]

noncomputable def freeEquiv (P : Pointed.{0}) : F P ≃* FreeGroup (S P) :=
  MonoidHom.toMulEquiv (toFree P) (ofFree P) (ofFree_toFree P) (toFree_ofFree P)

noncomputable def abEquiv (P : Pointed.{0}) : Fab P ≃+ FreeAbelianGroup (S P) :=
  MulEquiv.toAdditive (freeEquiv P).abelianizationCongr

lemma abEquiv_cls {P : Pointed.{0}} (s : S P) : abEquiv P (cls P s) = FreeAbelianGroup.of s := by
  change Additive.ofMul (Abelianization.of (toFree P (gen P s))) = _
  rw [toFree_gen]; rfl

noncomputable def basis (P : Pointed.{0}) : Module.Basis (S P) ℤ (Fab P) :=
  (FreeAbelianGroup.basis (S P)).map (abEquiv P).symm.toIntLinearEquiv

lemma basis_apply {P : Pointed.{0}} (s : S P) : basis P s = cls P s := by
  rw [basis, Module.Basis.map_apply]
  change (abEquiv P).symm _ = _
  rw [AddEquiv.symm_apply_eq, abEquiv_cls]
  simp [FreeAbelianGroup.basis]

lemma cls_point (P : Pointed.{0}) : cls P P.point = 0 := by
  rw [cls, gen_point, map_one]; rfl

/-! ### No non-trivial morphism to the tensor algebra -/

lemma unit_T {P : Pointed.{0}} {u : T P} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  let e := TensorAlgebra.equivFreeAlgebra (basis P)
  rcases unit_free (hu.map e) with h | h
  · left; apply e.injective; rw [h, map_one]
  · right; apply e.injective; rw [h, map_neg, map_one]

lemma sign (P : Pointed.{0}) (φ : ZF P →+* T P) (g : F P) :
    φ (MonoidAlgebra.of ℤ _ g) = 1 ∨ φ (MonoidAlgebra.of ℤ _ g) = -1 :=
  unit_T (((Group.isUnit g).map (MonoidAlgebra.of ℤ (F P))).map φ)

lemma F_subsingleton {P : Pointed.{0}} (h : Subsingleton P.X) (g : F P) : g = 1 := by
  have : MonoidHom.id (F P) = 1 := by
    apply PresentedGroup.ext
    intro x
    change gen P x = 1
    rw [Subsingleton.elim x P.point, gen_point]
  exact DFunLike.congr_fun this g

lemma one_ne_neg_one (P : Pointed.{0}) : (1 : T P) ≠ -1 := by
  intro h
  have := congrArg (TensorAlgebra.algebraMapInv (R := ℤ) (M := Fab P)) h
  rw [map_neg, map_one] at this
  norm_num at this

lemma ZF_map_of {P Q : Pointed.{0}} (f : P ⟶ Q) (g : F P) :
    ZF.map f (MonoidAlgebra.of ℤ _ g) = MonoidAlgebra.of ℤ _ (F.map f g) := by
  simp [ZF.map]

lemma uniq (X : SimplexCategoryᵒᵖ ⥤ Pointed.{0}) (hX : Subsingleton (X.obj (op ⦋0⦌)).X)
    (φ : ∀ n, ZF (X.obj n) →+* T (X.obj n))
    (hφ : ∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (a : ZF (X.obj n)),
      φ m (ZF.map (X.map f) a) = T.map (X.map f) (φ n a)) (n) (a : ZF (X.obj n)) :
    φ n a = algebraMap ℤ _ (aug _ a) := by
  have h1 : ∀ g, φ n (MonoidAlgebra.of ℤ _ g) = 1 := by
    intro g
    refine (sign _ _ g).resolve_right fun hneg => ?_
    let f : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
    have h := hφ n _ f (MonoidAlgebra.of ℤ _ g)
    rw [ZF_map_of, F_subsingleton hX (F.map (X.map f) g), map_one, map_one, hneg, map_neg, map_one] at h
    exact one_ne_neg_one _ h
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h1]; simp [aug]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul z a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

/-! ### The canonical morphism from the tensor algebra -/

noncomputable def psi (P : Pointed.{0}) : T P →ₐ[ℤ] ZF P :=
  TensorAlgebra.lift ℤ ((basis P).constr ℤ fun s => MonoidAlgebra.of ℤ _ (gen P s) - 1)

lemma psi_cls (P : Pointed.{0}) (x : P.X) :
    psi P (TensorAlgebra.ι ℤ (cls P x)) = MonoidAlgebra.of ℤ _ (gen P x) - 1 := by
  by_cases h : x = P.point
  · subst h
    rw [cls_point, gen_point, map_zero, map_zero, map_one, sub_self]
  · rw [psi, TensorAlgebra.lift_ι_apply]
    have := (basis P).constr_basis ℤ (fun s => MonoidAlgebra.of ℤ _ (gen P s) - 1) ⟨x, h⟩
    rw [basis_apply] at this
    exact this

lemma T_map_cls {P Q : Pointed.{0}} (f : P ⟶ Q) (x : P.X) :
    T.map f (TensorAlgebra.ι ℤ (cls P x)) = TensorAlgebra.ι ℤ (cls Q (f.toFun x)) := by
  change TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ (cls P x)) = _
  rw [TensorAlgebra.lift_ι_apply]
  change TensorAlgebra.ι ℤ (Additive.ofMul (Abelianization.of (F.map f (gen P x)))) = _
  rfl

lemma F_map_gen {P Q : Pointed.{0}} (f : P ⟶ Q) (x : P.X) : F.map f (gen P x) = gen Q (f.toFun x) :=
  PresentedGroup.toGroup.of _

lemma psi_nat {P Q : Pointed.{0}} (f : P ⟶ Q) (a : T P) : psi Q (T.map f a) = ZF.map f (psi P a) := by
  have : (psi Q).comp (T.map f).toIntAlgHom = (ZF.map f).toIntAlgHom.comp (psi P) := by
    apply TensorAlgebra.hom_ext
    apply (basis P).ext
    intro s
    rw [basis_apply]
    change psi Q (T.map f (TensorAlgebra.ι ℤ (cls P s))) = ZF.map f (psi P (TensorAlgebra.ι ℤ (cls P s)))
    rw [T_map_cls, psi_cls, psi_cls, map_sub, map_one, ZF_map_of, F_map_gen]
  exact DFunLike.congr_fun this a

/-- Positive words embed in the free group. -/
lemma words_injective (A : Type) :
    Function.Injective (FreeMonoid.lift (FreeGroup.of : A → FreeGroup A)) := by
  classical
  have h : ∀ w : FreeMonoid A, FreeMonoid.lift (FreeGroup.of : A → FreeGroup A) w =
      FreeGroup.mk (w.toList.map fun a => (a, true)) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => simp [FreeGroup.one_eq_mk]
    | of_mul a w ih => rw [map_mul, ih]; simp [FreeGroup.of, FreeGroup.mul_mk]
  have hr : ∀ l : List A, FreeGroup.reduce (l.map fun a => (a, true)) = l.map fun a => (a, true) := by
    intro l
    apply FreeGroup.IsReduced.reduce_eq
    unfold FreeGroup.IsReduced
    rw [List.isChain_map]
    induction l with
    | nil => exact List.isChain_nil
    | cons a l ih => cases l <;> simp_all
  intro v w hvw
  rw [h, h] at hvw
  have h2 := congrArg FreeGroup.toWord hvw
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hr, hr] at h2
  exact FreeMonoid.toList.injective
    (List.map_injective_iff.2 (fun a b h => congrArg Prod.fst h) h2)

lemma psi_injective (P : Pointed.{0}) : Function.Injective (psi P) := by
  let e := TensorAlgebra.equivFreeAlgebra (basis P)
  let up : FreeAlgebra ℤ (S P) →ₐ[ℤ] FreeAlgebra ℤ (S P) := FreeAlgebra.lift ℤ fun s => FreeAlgebra.ι ℤ s + 1
  let dn : FreeAlgebra ℤ (S P) →ₐ[ℤ] FreeAlgebra ℤ (S P) := FreeAlgebra.lift ℤ fun s => FreeAlgebra.ι ℤ s - 1
  have hud : up.comp dn = AlgHom.id ℤ _ := by
    apply FreeAlgebra.hom_ext; funext s; simp [up, dn]
  let j : FreeMonoid (S P) →* F P := FreeMonoid.lift fun s => gen P s
  have hj : Function.Injective j := by
    have : (toFree P).comp j = FreeMonoid.lift FreeGroup.of := by
      apply FreeMonoid.hom_eq; intro s; simp [j, toFree_gen]
    have h2 := words_injective (S P)
    rw [← this] at h2
    exact Function.Injective.of_comp h2
  let J : FreeAlgebra ℤ (S P) →ₐ[ℤ] ZF P :=
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ j).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom
  have hJ : Function.Injective J :=
    (MonoidAlgebra.mapDomain_injective hj).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  have hfac : psi P = (J.comp dn).comp e.toAlgHom := by
    apply TensorAlgebra.hom_ext
    apply (basis P).ext
    intro s
    have h1 : e (TensorAlgebra.ι ℤ (basis P s)) = FreeAlgebra.ι ℤ s := TensorAlgebra.equivFreeAlgebra_ι_apply _ _
    change psi P (TensorAlgebra.ι ℤ (basis P s)) = J (dn (e (TensorAlgebra.ι ℤ (basis P s))))
    rw [h1, basis_apply, psi_cls]
    have h2 : J (FreeAlgebra.ι ℤ s) = MonoidAlgebra.of ℤ _ (gen P s) := by
      simp [J, j, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    have h3 : dn (FreeAlgebra.ι ℤ s) = FreeAlgebra.ι ℤ s - 1 := by simp [dn]
    rw [h3, map_sub, map_one, h2]
  have hdn : Function.Injective dn := by
    intro a b hab
    have := congrArg up hab
    have h1 : ∀ c, up (dn c) = c := fun c => DFunLike.congr_fun hud c
    rwa [h1, h1] at this
  rw [hfac]
  exact (hJ.comp hdn).comp e.injective

end BottSamelson230947

open BottSamelson230947 in
theorem OMA.solution : type_of% @OMA.S_mo_230947_c2.main :=
  ⟨fun X => ⟨fun n => (psi (X.obj n)).toRingHom, fun _ _ f a => psi_nat (X.map f) a,
    fun n => ⟨psi_injective _, psi_cls _⟩⟩, sign, uniq⟩
