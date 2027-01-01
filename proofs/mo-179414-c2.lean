import OMAStatements.S_mo_179414_c2
import Mathlib.Init

open OMA.S_mo_179414_c2

theorem OMA.solution : type_of% @OMA.S_mo_179414_c2.main := by
  constructor
  · intro q hq
    obtain ⟨a,b,c⟩ := q
    unfold unit at hq
    dsimp only at hq
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩
      simp only [phi, mulC, mulH, Prod.mk.injEq]
      have h := congrArg (fun t => y*v*t) hq
      grind
    · rintro ⟨x,y⟩
      simp only [phi, nH, nC]
      have h := congrArg (fun t => y^2*t) hq
      grind
    · simp [phi, Rat.one_mul]
  · refine ⟨(0,1), (0,1), ?_, ?_, ?_⟩ <;> decide +kernel
