import OMAStatements.S_mo_193949
import Mathlib

section
open scoped TensorProduct

variable {k K L A B C : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] [CommRing A] [CommRing B] [CommRing C]

variable (K C) in
private noncomputable def incl [Algebra k C] : K ⊗[k] C →ₐ[K] L ⊗[k] C :=
  ((Algebra.TensorProduct.cancelBaseChange k K L L C).toAlgHom.restrictScalars K).comp
    Algebra.TensorProduct.includeRight

private lemma incl_tmul [Algebra k C] (r : K) (c : C) : incl (L := L) K C (r ⊗ₜ[k] c) = algebraMap K L r ⊗ₜ c := by
  simp [incl, Algebra.algebraMap_eq_smul_one]

private lemma incl_injective [Algebra k C] : Function.Injective (incl (k := k) (L := L) K C) :=
  (Algebra.TensorProduct.cancelBaseChange k K L L C).injective.comp
    (Module.FaithfullyFlat.tensorProduct_mk_injective (B := L) _)

variable (k K L C) in
private lemma exists_double [Bialgebra k C] :
    ∃ D : (K ⊗[k] C) ⊗[K] (K ⊗[k] C) →ₗ[K] (L ⊗[k] C) ⊗[L] (L ⊗[k] C), Function.Injective D ∧
      (∀ x y, D (x ⊗ₜ y) = incl K C x ⊗ₜ incl K C y) ∧
      ∀ x, D (Coalgebra.comul x) = Coalgebra.comul (incl K C x) := by
  let D := (TensorProduct.AlgebraTensorModule.distribBaseChange K L _ _ ≪≫ₗ
    TensorProduct.congr (Algebra.TensorProduct.cancelBaseChange k K L L C).toLinearEquiv
      (Algebra.TensorProduct.cancelBaseChange k K L L C).toLinearEquiv).toLinearMap.restrictScalars K ∘ₗ
    TensorProduct.mk K L _ 1
  have hD : ∀ x y : K ⊗[k] C, D (x ⊗ₜ y) = incl (L := L) K C x ⊗ₜ incl K C y := fun _ _ => rfl
  refine ⟨D, fun x y h => Module.FaithfullyFlat.tensorProduct_mk_injective (B := L) _ (by simpa [D] using h),
    hD, fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r c =>
    rw [incl_tmul]
    simp only [TensorProduct.comul_tmul, CommSemiring.comul_apply]
    induction Coalgebra.comul (R := k) c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hD, incl_tmul]
    | add u v hu hv => simp_all [TensorProduct.tmul_add]
  | add x y hx hy => simp_all

private lemma comul_comp [Bialgebra k A] [Bialgebra k B] (e : L ⊗[k] A ≃ₐc[L] L ⊗[k] B)
    (F : K ⊗[k] A →ₗ[K] K ⊗[k] B) (h : ∀ x, incl K B (F x) = e (incl K A x)) :
    TensorProduct.map F F ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ F := by
  obtain ⟨DA, -, hAt, hAc⟩ := exists_double k K L A
  obtain ⟨DB, inj, hBt, hBc⟩ := exists_double k K L B
  have key : ∀ t, DB (TensorProduct.map F F t) = TensorProduct.map e.toLinearMap e.toLinearMap (DA t) :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul => simp [hAt, hBt, h]; rfl
      | add => simp_all
  refine LinearMap.ext fun x => inj ?_
  rw [LinearMap.comp_apply, key, hAc, LinearMap.comp_apply, hBc, h]
  exact CoalgHomClass.map_comp_comul_apply e _

private lemma counit_incl [Bialgebra k C] (x : K ⊗[k] C) :
    Coalgebra.counit (R := L) (incl (L := L) K C x) = algebraMap K L (Coalgebra.counit x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r c => simp [incl_tmul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp [hx, hy]

private lemma descend [Bialgebra k A] [Bialgebra k B] (e : L ⊗[k] A ≃ₐc[L] L ⊗[k] B) (s : Finset A)
    (hs : Algebra.adjoin k (s : Set A) = ⊤) (h : ∀ a ∈ s, e (1 ⊗ₜ a) ∈ (incl K B).range)
    (x : K ⊗[k] A) : ∃ y, incl K B y = e (incl K A x) :=
  Algebra.adjoin_le (S := (incl K B).range.comap ((e.toAlgEquiv.toAlgHom.restrictScalars K).comp (incl K A)))
    (Set.image_subset_iff.2 fun a ha => by simpa [incl_tmul] using h a ha)
    ((Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hs).ge trivial)

private lemma exists_finset_mem [Algebra k C] (z : AlgebraicClosure k ⊗[k] C) :
    ∃ S : Finset (AlgebraicClosure k), ∀ K : IntermediateField k (AlgebraicClosure k),
      (S : Set (AlgebraicClosure k)) ⊆ K → z ∈ (incl K C).range := by
  classical
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨T.image Prod.fst, fun K h => sum_mem fun p hp =>
    ⟨⟨p.1, h (Finset.mem_image_of_mem _ hp)⟩ ⊗ₜ p.2, incl_tmul _ _⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_193949.main := by
  intro k _ A B _ _ _ _ hA hB ⟨e⟩
  classical
  obtain ⟨sA, hsA⟩ := hA.out
  obtain ⟨sB, hsB⟩ := hB.out
  choose SA hSA using fun a : A => exists_finset_mem (e (1 ⊗ₜ[k] a))
  choose SB hSB using fun b : B => exists_finset_mem (e.symm (1 ⊗ₜ[k] b))
  let K := IntermediateField.adjoin k (↑(sA.biUnion SA ∪ sB.biUnion SB) : Set (AlgebraicClosure k))
  choose f hf using descend (K := K) e sA hsA fun a ha => hSA a K fun z hz =>
    IntermediateField.subset_adjoin k _ (by simp at hz ⊢; exact .inl ⟨a, ha, hz⟩)
  choose g hg using descend (K := K) e.symm sB hsB fun b hb => hSB b K fun z hz =>
    IntermediateField.subset_adjoin k _ (by simp at hz ⊢; exact .inr ⟨b, hb, hz⟩)
  refine ⟨K, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ⟨{
    toFun := f
    invFun := g
    left_inv := fun x => incl_injective (by rw [hg, hf]; exact e.symm_apply_apply _)
    right_inv := fun y => incl_injective (by rw [hf, hg]; exact e.apply_symm_apply _)
    map_add' := fun x y => incl_injective ((hf _).trans (by simp [hf]))
    map_mul' := fun x y => incl_injective ((hf _).trans (by simp [hf]))
    map_smul' := fun c x => incl_injective ((hf _).trans (by rw [map_smul, map_smul (incl K B), hf]; exact e.toLinearMap.map_smul_of_tower c _))
    counit_comp := LinearMap.ext fun x => (algebraMap K (AlgebraicClosure k)).injective <| by
      change algebraMap K (AlgebraicClosure k) (Coalgebra.counit (f x)) =
        algebraMap K (AlgebraicClosure k) (Coalgebra.counit x)
      rw [← counit_incl, hf, CoalgHomClass.counit_comp_apply, counit_incl]
    map_comp_comul := comul_comp e _ hf }⟩⟩

end
