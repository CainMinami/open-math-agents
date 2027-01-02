import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, fun x y h => ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simp only [Prod.mk.injEq, neg_inj] at hab
    exact Prod.ext hab.1 hab.2
  · refine ⟨by nlinarith, ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at h
      have hx : x ^ 2 = 1 := by linarith
      exact ⟨sq_eq_one_iff.mp hx, hy0⟩
    · rintro ⟨_, hy0⟩
      linarith
