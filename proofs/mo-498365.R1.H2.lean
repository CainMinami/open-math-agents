import OMAReductions.R_mo_498365_R1

-- Step mo-498365.R1.H2: hypothesis H2 of reduction mo-498365.R1
-- Credit: @thatoneguy006
-- H2 := ∀ (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7), ¬ Nonempty ι → IsComplexAtlas ι U ψ →       ∃ (N : Set E7) (d : ℕ), (d = 2 ∨ d = 4) ∧ IsAlmostComplexSubmanifold U ψ N d

theorem OMA.solution : OMA.R_mo_498365_R1.H2 := by
  intro ι U ψ h atlas
  let x : OMA.S_mo_498365.E7 := PiLp.single 2 (0 : Fin 7) (1 : ℝ)
  obtain ⟨i, _⟩ := atlas.cover x (by
    change ‖x‖ = 1
    simp [x])
  exact (h ⟨i⟩).elim
