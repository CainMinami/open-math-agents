import OMAStatements.S_mo_89072

open OMA.S_mo_89072 MonoidAlgebra TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_89072.main := by
  let f : ZMod 2 →* ℕ := ⟨⟨Fin.val, rfl⟩, by decide⟩
  let e : ℤ[ZMod 2] := single 0 1
  let m : Module ℤ[ZMod 2] ℤ[ℕ] := Module.compHom _ (mapDomainRingHom ℤ f)
  have flat : Module.Flat ℤ[ZMod 2] ℤ[ℕ] := by
    refine .of_retract (equivariantOfLinearOfComm (AddMonoidHom.mk'
        (fun v => e ⊗ₜ[ℤ] (e • v) + (1 - e) ⊗ₜ ((1 - e) • v))
        fun a b => by simp [smul_add, tmul_add, add_add_add_comm]).toIntLinearMap fun g v => ?_)
      (LinearMap.liftBaseChange _ .id) (LinearMap.ext fun v => ?_)
    · obtain rfl | rfl : g = 0 ∨ g = 1 := by revert g; decide
      · simp [e, smul_smul, sub_mul, mul_sub, smul_tmul']
      · simp [← one_def]
    · simp [e, smul_smul, sub_smul, smul_sub, sub_mul]
  let := m.toDistribMulAction
  let : Module ℤ[ZMod 2] ℤ := Module.compHom ℤ (augHom _)
  refine ⟨ZMod 2, ℕ, _, _, f, Nat.units_eq_one, Fin.val_injective,
    fun h => (h 2).elim fun x => (Fin.isLt x).ne,
    Function.bijective_iff_has_inverse.2 ⟨(1 ⊗ₜ ·), fun t => ?_,
      fun z => (by simp : augHom ℕ 1 * z = z)⟩, flat⟩
  induction t with
  | tmul x z =>
    have h2 (y) : (mapDomainRingHom ℤ f e * y) ⊗ₜ[ℤ[ZMod 2]] z = y ⊗ₜ z :=
      (smul_tmul e y z).trans (congrArg _ (by simp [e, augHom] : augHom _ e * z = z))
    have h3 : mapDomainRingHom ℤ f e * x = mapDomainRingHom ℤ f e * (augHom ℕ x • 1) := by
      rw [show mapDomainRingHom ℤ f e = single 0 1 from mapDomain_single]
      induction x using induction_linear <;> simp_all [augHom, mul_add, add_smul, ← zsmul_eq_mul']
    conv_rhs => rw [← h2 x, h3, h2, smul_tmul]
    rfl
  | _ => simp_all [tmul_add]
