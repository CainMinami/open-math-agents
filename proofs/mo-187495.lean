import OMAStatements.S_mo_187495

noncomputable section

open scoped TensorProduct Matrix

instance : LieRing (Fin 3 → ℂ) := Cross.lieRing

instance : LieAlgebra ℂ (Fin 3 → ℂ) := ⟨fun _ _ _ => map_smul _ _ _⟩

instance q1 : LieAlgebra.IsSimple ℂ (Fin 3 → ℂ) := by
  refine ⟨fun I => or_iff_not_imp_left.2 fun hI => eq_top_iff.2 fun u _ => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 hI)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    have key (u : Fin 3 → ℂ) (hu : u ⬝ᵥ x ≠ 0) : u ∈ I := by
      have h := I.add_mem (I.lie_mem (x := u) (I.lie_mem (x := u) hx)) (I.smul_mem (u ⬝ᵥ u) hx)
      rw [show ⁅u, ⁅u, x⁆⁆ = _ from cross_cross_eq_smul_sub_smul' u u x, sub_add_cancel] at h
      exact (I.toSubmodule.smul_mem_iff hu).1 h
    by_cases h : u ⬝ᵥ x = 0
    · have h1 := key (Pi.single j 1) (by simpa using hj)
      exact (I.toSubmodule.add_mem_iff_left h1).1 (key (u + Pi.single j 1) (by simpa [h] using hj))
    · exact key u h
  · have := congrFun (show Pi.single 0 1 ⨯₃ Pi.single 1 1 = (0 : Fin 3 → ℂ) from h.trivial _ _) 2
    simp [cross_apply] at this

def q2 : (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) := ∑ i, Pi.single i 1 ⊗ₜ Pi.single i 1

lemma q3 (x : Fin 3 → ℂ) : ⁅x, q2⁆ = 0 := by
  refine ((Pi.basisFun ℂ (Fin 3)).tensorProduct (Pi.basisFun ℂ (Fin 3))).ext_elem fun ⟨i, j⟩ => ?_
  simp only [q2, lie_sum, TensorProduct.LieModule.lie_tmul_right, show ∀ a b : Fin 3 → ℂ, ⁅a, b⁆ = a ⨯₃ b from fun _ _ => rfl]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, cross_apply]

def q4 : (Fin 3 → ℂ) →ₗ⁅ℂ,Fin 3 → ℂ⁆ (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  { LinearMap.inl ℂ _ _ with map_lie' := fun {_ _} => Prod.ext rfl (lie_zero _).symm }

def q5 : (Fin 3 → ℂ) →ₗ⁅ℂ,Fin 3 → ℂ⁆ (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  { LinearMap.inr ℂ _ _ with map_lie' := fun {_ _} => Prod.ext (lie_zero _).symm rfl }

def q6 := TensorProduct.LieModule.map q4 q5 q2 - TensorProduct.LieModule.map q5 q4 q2

lemma q7 : q6 ∈ OMA.S_mo_187495.skewSubmodule ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  ⟨sub_mem (Submodule.mem_sup_left ⟨q2, rfl⟩) (Submodule.mem_sup_right ⟨q2, rfl⟩),
    show TensorProduct.comm ℂ _ _ q6 + q6 = 0 by
      simp [q6, q2, Fin.sum_univ_three]⟩

theorem OMA.solution : type_of% @OMA.S_mo_187495.main := by
  let v : OMA.S_mo_187495.skewSubmodule ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) := ⟨q6, q7⟩
  have hv : v ≠ 0 := fun h => by
    have := congrArg (TensorProduct.lift ((dotProductBilin ℂ ℂ).compl₁₂ (LinearMap.fst ℂ _ _)
      (LinearMap.snd ℂ _ _))) (congrArg Subtype.val h)
    norm_num [v, q6, q2, q4, q5, Fin.sum_univ_three] at this
  refine ⟨ℂ, ?_, ?_, ?_, Fin 3 → ℂ, ?_, ?_, ?_, ?_, Fin 3 → ℂ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try infer_instance
  refine ⟨{ Submodule.span ℂ {v} with lie_mem := fun {x y} hy => ?_ }, finrank_span_singleton hv⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have : ⁅x, v⁆ = 0 := Subtype.ext <| show ⁅x, q6⁆ = 0 by simp [q6, ← LieModuleHom.map_lie, q3]
  simp [this]

end
