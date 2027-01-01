import OMAStatements.S_mo_154357_c2
open OMA.S_mo_154357_c2
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits

namespace FiberComparison
variable {k E R : Type} [Field k] [Field E] [CommRing R] [Algebra k E] [Algebra k R]

lemma coord {ι : Type} (b : Module.Basis ι k R) (σ : E ≃ₐ[k] E) (z : E ⊗[k] R) (i : ι) :
    (b.baseChange E).repr (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k R) z) i =
      σ ((b.baseChange E).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

lemma retractScalar (k E : Type) [Field k] [Field E] [Algebra k E] :
    ∃ l : E →ₗ[k] k, ∀ t : k, l (algebraMap k E t) = t := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)
  exact ⟨l, fun t => DFunLike.congr_fun hl t⟩

lemma descent [IsGalois k E] (z : E ⊗[k] R) :
    Fixed k E R z ↔ ∃! r : R, (1 : E) ⊗ₜ[k] r = z := by
  constructor
  · intro hz
    let b := Module.Free.chooseBasis k R
    obtain ⟨l, hl⟩ := retractScalar k E
    let v := (b.baseChange E).repr z
    let r := b.repr.symm (v.mapRange l (map_zero l))
    refine ⟨r, ?_, fun s hs => ?_⟩
    · apply (b.baseChange E).repr.injective
      ext i
      have hi : v i ∈ Set.range (algebraMap k E) := by
        apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro σ
        exact (coord b σ z i).symm.trans (by rw [hz σ])
      obtain ⟨t, ht⟩ := hi
      rw [Module.Basis.baseChange_repr_tmul, ← Algebra.algebraMap_eq_smul_one]
      simp only [r, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
      change algebraMap k E (l (v i)) = v i
      rw [← ht, hl]
    · apply b.repr.injective
      ext i
      apply (algebraMap k E).injective
      rw [Algebra.algebraMap_eq_smul_one, ← Module.Basis.baseChange_repr_tmul E b, hs]
      have hi := congrArg (fun w => (b.baseChange E).repr w i) hs
      simp only [Module.Basis.baseChange_repr_tmul, ← Algebra.algebraMap_eq_smul_one] at hi
      simp only [r, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, v, ← hi, hl]
  · rintro ⟨r, rfl, _⟩ σ
    simp

lemma reducedDown (k E R : Type) [Field k] [Field E] [CommRing R] [Algebra k E] [Algebra k R]
    [IsReduced (E ⊗[k] R)] : IsReduced R :=
  isReduced_of_injective _ (Algebra.TensorProduct.includeRight_injective
    (B := R) (algebraMap k E).injective)

lemma reducedUp (k E R : Type) [Field k] [Field E] [CommRing R] [Algebra k E] [Algebra k R]
    [IsGalois k E] [IsReduced R] : IsReduced (E ⊗[k] R) := by
  classical
  constructor
  intro z hz
  let b := Module.Free.chooseBasis k R
  let B := b.baseChange E
  generalize hn : (B.repr z).support.card = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_contra hne
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (show B.repr z ≠ 0 from (map_ne_zero_iff B.repr B.repr.injective).mpr hne)
    let w := (B.repr z i)⁻¹ • z
    have hw : B.repr w i = 1 := by
      simp [w, inv_mul_cancel₀ (Finsupp.mem_support_iff.mp hi)]
    have hwN : IsNilpotent w := hz.smul _
    have hf : Fixed k E R w := by
      intro σ
      let g := Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k R)
      apply sub_eq_zero.mp
      apply ih (B.repr (g w - w)).support.card _ (g w - w) _ rfl
      · rw [← hn]
        apply Finset.card_lt_card
        refine ⟨?_, fun h => ?_⟩
        · intro j hj
          simp only [Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply, g, B, coord] at hj
          contrapose! hj
          simp [w, B, Finsupp.notMem_support_iff.mp hj]
        · have hh := Finsupp.mem_support_iff.mp (h hi)
          rw [map_sub, Finsupp.sub_apply, show B.repr (g w) i = σ (B.repr w i) from coord b σ w i,
            hw, map_one, sub_self] at hh
          exact hh rfl
      · exact (nilradical (E ⊗[k] R)).sub_mem (hwN.map g) hwN
    obtain ⟨r, hr, _⟩ := (descent w).mp hf
    have hrN : IsNilpotent r := by
      obtain ⟨m, hm⟩ := hwN
      refine ⟨m, Algebra.TensorProduct.includeRight_injective (B := R)
        (algebraMap k E).injective ?_⟩
      rw [map_zero, map_pow]
      exact (congrArg (· ^ m) hr).trans hm
    rw [hrN.eq_zero, TensorProduct.tmul_zero] at hr
    simp [← hr] at hw

lemma obstruction (k A : Type) [Field k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (p : ℕ) [ExpChar k p] (c : k) (hc : ∀ t : k, t ^ p ≠ c) :
    ∃ z : A ⊗[k] A, z ≠ 0 ∧ z ^ p = 0 ∧ Fixed k A A z ∧
        ¬ ∃ r : A, (1 : A) ⊗ₜ[k] r = z := by
  have : ExpChar A p := expChar_of_injective_ringHom (algebraMap k A).injective p
  have : Nontrivial (A ⊗[k] A) :=
    Function.Injective.nontrivial (Algebra.TensorProduct.includeRight_injective
      (B := A) (algebraMap k A).injective)
  have : ExpChar (A ⊗[k] A) p :=
    expChar_of_injective_ringHom (algebraMap k (A ⊗[k] A)).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed k
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k A c) (expChar_pos k p)
  let z : A ⊗[k] A := x ⊗ₜ[k] 1 - (1 : A) ⊗ₜ[k] x
  have hn : z ^ p = 0 := by
    dsimp [z]
    rw [sub_pow_expChar, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, hx, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  have hne : z ≠ 0 := by
    intro he
    obtain ⟨l, hl⟩ := retractScalar k A
    have hl1 : l 1 = 1 := by simpa using hl 1
    have hh := congrArg (fun w => TensorProduct.rid k A
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) l w)) (sub_eq_zero.mp he)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, hl1,
      one_smul, ← Algebra.algebraMap_eq_smul_one] at hh
    apply hc (l x)
    apply (algebraMap k A).injective
    rw [map_pow, ← hh, hx]
  refine ⟨z, hne, hn, ?_, ?_⟩
  · intro σ
    have hs : σ x = x := by
      apply frobenius_inj A p
      change (σ x) ^ p = x ^ p
      rw [← map_pow, hx, σ.commutes]
    simp [z, hs]
  · rintro ⟨r, hr⟩
    have hr0 : r ^ p = 0 := by
      apply Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap k A).injective
      rw [map_zero, map_pow]
      exact (congrArg (· ^ p) hr).trans hn
    rw [eq_zero_of_pow_eq_zero hr0, TensorProduct.tmul_zero] at hr
    exact hne hr.symm

open AlgebraicGeometry

lemma redIso {X Y : Scheme.{0}} (e : X ≅ Y) :
    AlgebraicGeometry.IsReduced X ↔ AlgebraicGeometry.IsReduced Y :=
  ⟨fun _ => isReduced_of_isOpenImmersion e.inv, fun _ => isReduced_of_isOpenImmersion e.hom⟩

lemma chart (k E : Type) [Field k] [Field E] [Algebra k E] (D : CommRingCat.{0})
    (q : Spec D ⟶ Spec (CommRingCat.of k)) :
    (AlgebraicGeometry.IsReduced (pullback q (sp k E)) → AlgebraicGeometry.IsReduced (Spec D)) ∧
    (IsGalois k E → AlgebraicGeometry.IsReduced (Spec D) →
      AlgebraicGeometry.IsReduced (pullback q (sp k E))) := by
  let : Algebra k D := (Spec.preimage q).hom.toAlgebra
  have e : pullback q (sp k E) ≅ Spec (CommRingCat.of (E ⊗[k] D)) :=
    pullbackSymmetry _ _ ≪≫ pullback.congrHom rfl (Spec.map_preimage q).symm ≪≫
      pullbackSpecIso k E D
  rw [redIso e, affine_isReduced_iff, affine_isReduced_iff]
  exact ⟨fun _ => reducedDown k E D, fun _ _ => reducedUp k E D⟩

lemma compare (k E : Type) [Field k] [Field E] [Algebra k E] (X : Scheme.{0})
    (q : X ⟶ Spec (CommRingCat.of k)) :
    (AlgebraicGeometry.IsReduced (pullback q (sp k E)) → AlgebraicGeometry.IsReduced X) ∧
    (IsGalois k E → AlgebraicGeometry.IsReduced X →
      AlgebraicGeometry.IsReduced (pullback q (sp k E))) := by
  let U := X.affineCover
  let V := U.pullback₁ (pullback.fst q (sp k E))
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ V,
    AlgebraicGeometry.IsReduced.iff_of_openCover _ U]
  have e (i : U.I₀) : V.X i ≅ pullback (U.f i ≫ q) (sp k E) :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso q (sp k E) (U.f i)
  constructor
  · intro h i
    exact (chart k E _ (U.f i ≫ q)).1 ((redIso (e i)).mp (h i))
  · intro hg h i
    exact (redIso (e i)).mpr ((chart k E _ (U.f i ≫ q)).2 hg (h i))

end FiberComparison

open FiberComparison in
theorem OMA.solution : type_of% @OMA.S_mo_154357_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f y S A _ _ _ _ _ _
    have hs := FiberComparison.compare (Y.residueField y) S _ (f.fiberToSpecResidueField y)
    have ha := FiberComparison.compare (Y.residueField y) A _ (f.fiberToSpecResidueField y)
    exact ⟨⟨hs.1, hs.2 inferInstance⟩, fun h => hs.2 inferInstance (ha.1 h)⟩
  · intro k S _ _ _ _ R _ _ z
    exact descent z
  · intro k S A _ _ _ _ _ _ _ p _ h
    obtain ⟨c, hc⟩ := h
    exact ⟨reducedUp k S A, obstruction k A p c hc⟩
