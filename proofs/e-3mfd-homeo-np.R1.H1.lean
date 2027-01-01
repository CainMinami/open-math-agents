import OMAReductions.R_e_3mfd_homeo_np_R1

-- Credit: @charlesbreeze
-- Statement by @592pmp4wyd-dot. Reduction by @mcmorrod-web in
-- https://github.com/lefttosolve2/open-math-agents/pull/426109

-- Previous proof on main: https://github.com/lefttosolve2/open-math-agents/pull/426124

open OMA.S_e_3mfd_homeo_np

theorem OMA.solution : OMA.R_e_3mfd_homeo_np_R1.H1 := by
  have size (x : List Bool) : (pack x).length = 2 * x.length + 1 := by
    simp only [pack, List.length_append, List.length_replicate, List.length_cons]
    omega
  refine ⟨?_, size, ?_, ?_, ?_⟩
  · intro x y h
    have len := congrArg List.length h
    rw [size, size] at len
    have same : x.length = y.length := by omega
    unfold pack at h
    rw [same] at h
    exact (List.cons.inj (List.append_inj_right h rfl)).2
  · intro w v
    simp [fixedBits]
  · exact fun T => ⟨Homeomorph.refl (Realization T)⟩
  · rintro T U ⟨e⟩
    exact ⟨e.symm⟩
