import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d hlo hhi hs _ hp hm h
  have hd' : d = 343 ∨ d = 391 ∨ d = 439 ∨ d = 487 ∨ d = 535 ∨ d = 583 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | refine (hm ?_).elim <;> simp <;> done
    | refine (hp ?_).elim <;> norm_num <;> done
    | exact (Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)).elim
    | exact ⟨5, 7, 9, by decide, by decide, by decide⟩
    | exact ⟨5, 13, 7, by decide, by decide, by decide⟩
    | exact ⟨11, 7, 9, by decide, by decide, by decide⟩
