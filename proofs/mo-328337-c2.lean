import OMAStatements.S_mo_328337_c2
open OMA.S_mo_328337_c2

theorem OMA.solution : type_of% @OMA.S_mo_328337_c2.main := by
  constructor
  · intro K G A _ _ _ _ P t u χ ψ D E hD hE hc
    obtain ⟨ct, dt, ld⟩ := hD
    obtain ⟨cu, eu, le⟩ := hE
    refine ⟨fun g => by rw [mul_assoc, cu g, ← mul_assoc, ct g, mul_assoc], ?_, ?_⟩
    · intro g x hx
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      apply Submodule.sub_mem
      · rw [mul_assoc]
        exact dt _ _ (eu g x hx)
      · apply Submodule.smul_mem
        rw [ct u, mul_assoc]
        exact eu _ _ (dt g x hx)
    · intro g x hx y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        MonoidHom.mul_apply]
      rw [le g x hx, map_add, map_smul, ld _ _ (eu g x hx), ld g x hx,
        ld g x hx, map_add, map_smul, le _ _ (dt g x hx), le g x hx]
      have cancel : χ u * (ψ t * ψ g) = ψ g := by rw [← mul_assoc, hc, one_mul]
      simp only [map_mul, smul_add, smul_smul, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_sub, cancel]
      module
  · intro K A _ _ _ P D
    exact ⟨fun h => h.2, fun h => ⟨fun g => mul_comm _ g, h⟩⟩
