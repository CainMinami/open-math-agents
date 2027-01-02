import OMAStatements.S_arxiv_2309_01388_c2
import Mathlib

namespace KC1Complete

open TensorProduct

/-- Over a noetherian `I`-adically complete ring every finite module is `I`-adically complete:
`M ≅ R ⊗ M ≅ R̂ ⊗ M ≅ M̂`, and the composite is the canonical map. -/
theorem complete_of_finite (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  have e1 : Function.Bijective (AdicCompletion.of I R) :=
    AdicCompletion.of_bijective_iff.mpr inferInstance
  let eR : R ≃ₗ[R] AdicCompletion I R := LinearEquiv.ofBijective _ e1
  have hT := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M
  have hc : Function.Bijective ((AdicCompletion.ofTensorProduct I M) ∘
      (LinearEquiv.rTensor M eR) ∘ (TensorProduct.lid R M).symm) :=
    hT.comp ((LinearEquiv.rTensor M eR).bijective.comp (TensorProduct.lid R M).symm.bijective)
  have heq : ((AdicCompletion.ofTensorProduct I M) ∘
      (LinearEquiv.rTensor M eR) ∘ (TensorProduct.lid R M).symm) = AdicCompletion.of I M := by
    funext x
    have h1 : AdicCompletion.of I R 1 = 1 := by
      rw [← map_one (algebraMap R (AdicCompletion I R))]; rfl
    simp [eR, AdicCompletion.ofTensorProduct_tmul, h1]
  rw [heq] at hc
  exact AdicCompletion.of_bijective_iff.mp hc

end KC1Complete

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388_c2.main := by
  intro R _ _ I _ M N _ _ _ _ _ _
  have hN : IsAdicComplete I N := KC1Complete.complete_of_finite R I N
  refine ⟨KC1Complete.complete_of_finite R I M, fun f hf => ?_⟩
  -- the compatible family, applied to `x mod Iⁿ`, is a point of the completion of `N`
  let c : M →ₗ[R] AdicCompletion I N :=
    { toFun := fun x => ⟨fun n => f n (Submodule.mkQ _ x), fun {m n} h => by
        have := congrArg (fun φ => φ (Submodule.mkQ (I ^ n • ⊤ : Submodule R M) x)) (hf m n h)
        simp only [LinearMap.comp_apply] at this
        rw [this]
        rfl⟩
      map_add' := fun x y => by
        apply AdicCompletion.ext; intro n
        simp only [map_add]
        rfl
      map_smul' := fun r x => by
        apply AdicCompletion.ext; intro n
        simp only [map_smul, RingHom.id_apply]
        rfl }
  let e := AdicCompletion.ofLinearEquiv I N
  have key : ∀ (g : M →ₗ[R] N), (∀ n : ℕ,
      (f n).comp (Submodule.mkQ (I ^ n • ⊤ : Submodule R M)) =
        (Submodule.mkQ (I ^ n • ⊤ : Submodule R N)).comp g) ↔ e.toLinearMap.comp g = c := by
    intro g
    constructor
    · intro hg
      apply LinearMap.ext; intro x
      apply AdicCompletion.ext; intro n
      have := congrArg (fun φ => φ x) (hg n)
      simp only [LinearMap.comp_apply] at this
      change (AdicCompletion.of I N (g x)).val n = f n (Submodule.mkQ _ x)
      rw [AdicCompletion.of_apply, this]
    · intro hg n
      apply LinearMap.ext; intro x
      have := congrArg (fun y : AdicCompletion I N => y.val n) (congrArg (fun φ => φ x) hg)
      simp only [LinearMap.comp_apply] at this
      change (AdicCompletion.of I N (g x)).val n = _ at this
      rw [AdicCompletion.of_apply] at this
      simp only [LinearMap.comp_apply]
      rw [this]
      rfl
  refine ⟨e.symm.toLinearMap.comp c, ?_, ?_⟩
  · refine (key _).mpr ?_
    apply LinearMap.ext; intro x
    simp
  · intro g hg
    rw [key] at hg
    apply LinearMap.ext; intro x
    have := congrArg (fun φ => φ x) hg
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← this, LinearEquiv.symm_apply_apply]
