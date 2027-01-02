import OMAStatements.S_mo_433431_c2
import Mathlib

namespace W0_433431

open TensorProduct

lemma two_inj : Function.Injective (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  intro a b h
  change (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) a = (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) b at h
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
    two_nsmul, two_nsmul] at h
  omega

lemma one_tmul_ne : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  rw [TensorProduct.rid_tmul, map_zero, one_smul] at this
  exact one_ne_zero this

lemma two_not_inj : ¬ Function.Injective ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor (ZMod 2)) := by
  intro hinj
  apply one_tmul_ne
  apply hinj
  rw [map_zero, LinearMap.lTensor_tmul]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [two_nsmul, TensorProduct.tmul_add, ← TensorProduct.add_tmul]
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, TensorProduct.zero_tmul]

lemma not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hf
  exact two_not_inj (Module.Flat.lTensor_preserves_injective_linearMap _ two_inj)

end W0_433431

open W0_433431 in
theorem OMA.solution : type_of% @OMA.S_mo_433431_c2.main := by
  refine ⟨?_, ?_, two_inj, two_not_inj, not_flat⟩
  · intro K _ Q M N P _ _ _ _ _ _ _ _ f g h
    exact Module.Flat.lTensor_exact Q h
  · intro Q M N P _ _ _ _ _ f g
    exact ⟨fun h => Module.Flat.lTensor_exact Q h,
      fun h => Module.Flat.lTensor_preserves_injective_linearMap f h⟩
