import OMAStatements.S_mo_291001_c2
open TensorProduct Module

private theorem dim_dvd {K D R : Type} [Field K] [DivisionRing D] [Ring R]
    [Algebra K D] [Algebra K R] (f : D →ₐ[K] R) (I : Ideal R) :
    finrank K D ∣ finrank K I := by
  let _ : Module D I := Module.compHom I f.toRingHom
  let _ : IsScalarTower K D I := ⟨fun k d i => by
    change (f (k • d)) • i = k • (f d • i)
    rw [map_smul, smul_assoc]⟩
  exact ⟨finrank D I, (Module.finrank_mul_finrank K D I).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_291001_c2.main := by
  intro K A B _ _ _ _ _ _ _ h
  let R := A ⊗[K] B
  have leftInv : ∀ x : R, x ≠ 0 → ∃ y : R, y * x = 1 := by
    intro x hx
    let I : Ideal R := Submodule.span R {x}
    have hmem : x ∈ I := Submodule.subset_span (Set.mem_singleton x)
    have hd : finrank K R ∣ finrank K I := by
      rw [show finrank K R = finrank K A * finrank K B from
        Module.finrank_tensorProduct]
      exact h.mul_dvd_of_dvd_of_dvd
        (dim_dvd (Algebra.TensorProduct.includeLeft : A →ₐ[K] R) I)
        (dim_dvd (Algebra.TensorProduct.includeRight : B →ₐ[K] R) I)
    let J := I.restrictScalars K
    have hj : 0 < finrank K J := by
      let _ : Nontrivial J := ⟨⟨⟨x, hmem⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
      exact Module.finrank_pos
    have ht : J = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm J.finrank_le (Nat.le_of_dvd hj hd))
    have hone : (1 : R) ∈ J := by rw [ht]; exact Submodule.mem_top
    exact Submodule.mem_span_singleton.mp (show (1 : R) ∈ Submodule.span R {x} from hone)
  have units : ∀ x : R, x ≠ 0 → IsUnit x := by
    intro x hx
    obtain ⟨y, hy⟩ := leftInv x hx
    obtain ⟨z, hz⟩ := leftInv y (by intro e; simp [e] at hy)
    have he : z = x := by
      calc
        z = z * (y * x) := by rw [hy, mul_one]
        _ = x := by rw [← mul_assoc, hz, one_mul]
    exact ⟨⟨x, y, he ▸ hz, hy⟩, rfl⟩
  let _ : NoZeroDivisors R := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    exact Or.inr ((units x hx).mul_left_cancel (hxy.trans (mul_zero x).symm))⟩
  exact ⟨isNoetherian_of_tower K inferInstance, isNoetherian_of_tower K inferInstance,
    NoZeroDivisors.to_isDomain R, units⟩
