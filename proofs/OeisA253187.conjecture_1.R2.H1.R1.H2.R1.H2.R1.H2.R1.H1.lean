import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d hlo hhi hs h24 hp _ h
  have hd' : d = 319 ∨ d = 367 ∨ d = 415 ∨ d = 463 ∨ d = 511 ∨ d = 559 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | refine (hp ?_).elim <;> norm_num <;> done
    | exact ⟨11, 1, 5, by decide, by decide, by decide⟩
    | exact ⟨5, 1, 11, by decide, by decide, by decide⟩
    | exact ⟨5, 7, 11, by decide, by decide, by decide⟩
    | exact ⟨5, 1, 13, by decide, by decide, by decide⟩
