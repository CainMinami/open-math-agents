import OMAStatements.S_mo_47378_c2

open scoped TensorProduct
open OMA.S_mo_47378_c2

theorem OMA.solution : type_of% @OMA.S_mo_47378_c2.main := by
  intro R _ n
  constructor
  · ext x j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      TensorProduct.lid_symm_apply, coev, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.rTensor_tmul, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, ev, TensorProduct.lift.tmul,
      LinearMap.proj_apply, TensorProduct.rid_tmul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  · apply LinearMap.ext; intro φ
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      TensorProduct.rid_symm_apply, coev, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.lTensor_tmul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, ev, TensorProduct.lift.tmul,
      TensorProduct.lid_tmul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
