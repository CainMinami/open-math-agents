import OMAReductions.R_oeis_a330073_R1_H4_R1_H2_R1_H2_R1

-- Step oeis-a330073.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H4.R1.H2.R1.H2.R1
-- Credit: @srtsuch

open OMA.S_oeis_a330073

theorem OMA.solution : OMA.R_oeis_a330073_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro y h1 h2 hmod hexcl
  rcases hmod with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
  · -- y % 125 = 9
    have hy : y = 384 ∨ y = 509 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact absurd (by decide : 384 % 3125 ∈ _) hexcl
    · subst hy1
      exact ⟨11, by decide⟩
  · -- y % 125 = 14
    have hy : y = 389 ∨ y = 514 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      exact absurd (by decide : 514 % 3125 ∈ _) hexcl
  · -- y % 125 = 19
    have hy : y = 394 ∨ y = 519 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨13, by decide⟩
    · subst hy1
      exact ⟨22, by decide⟩
  · -- y % 125 = 39
    have hy : y = 414 ∨ y = 539 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      exact absurd (by decide : 539 % 3125 ∈ _) hexcl
  · -- y % 125 = 44
    have hy : y = 419 ∨ y = 544 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact absurd (by decide : 419 % 3125 ∈ _) hexcl
    · subst hy1
      exact absurd (by decide : 544 % 3125 ∈ _) hexcl
  · -- y % 125 = 49
    have hy : y = 424 ∨ y = 549 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨13, by decide⟩
    · subst hy1
      exact absurd (by decide : 549 % 3125 ∈ _) hexcl
  · -- y % 125 = 59
    have hy : y = 309 ∨ y = 434 ∨ y = 559 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      refine ⟨74, ?_⟩
      rw [show (74 : ℕ) = 49 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 309 = 557)]
      rw [show (49 : ℕ) = 24 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 557 = 998)]
      decide
    · subst hy1
      exact ⟨17, by decide⟩
    · subst hy2
      exact ⟨11, by decide⟩
  · -- y % 125 = 64
    have hy : y = 314 ∨ y = 439 ∨ y = 564 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      exact absurd (by decide : 439 % 3125 ∈ _) hexcl
    · subst hy2
      refine ⟨45, ?_⟩
      rw [show (45 : ℕ) = 20 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 564 = 1011)]
      decide
  · -- y % 125 = 74
    have hy : y = 324 ∨ y = 449 ∨ y = 574 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨17, by decide⟩
    · subst hy1
      exact ⟨11, by decide⟩
    · subst hy2
      exact ⟨17, by decide⟩
  · -- y % 125 = 84
    have hy : y = 334 ∨ y = 459 ∨ y = 584 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact absurd (by decide : 334 % 3125 ∈ _) hexcl
    · subst hy1
      exact absurd (by decide : 459 % 3125 ∈ _) hexcl
    · subst hy2
      refine ⟨26, ?_⟩
      rw [show (26 : ℕ) = 1 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 584 = 1045)]
      decide
  · -- y % 125 = 89
    have hy : y = 339 ∨ y = 464 ∨ y = 589 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact absurd (by decide : 339 % 3125 ∈ _) hexcl
    · subst hy1
      refine ⟨51, ?_⟩
      rw [show (51 : ℕ) = 26 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 464 = 831)]
      rw [show (26 : ℕ) = 1 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 831 = 1490)]
      decide
    · subst hy2
      exact ⟨15, by decide⟩
  · -- y % 125 = 94
    have hy : y = 344 ∨ y = 469 ∨ y = 594 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨11, by decide⟩
    · subst hy1
      exact absurd (by decide : 469 % 3125 ∈ _) hexcl
    · subst hy2
      refine ⟨36, ?_⟩
      rw [show (36 : ℕ) = 11 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 594 = 31880)]
      decide
  · -- y % 125 = 99
    have hy : y = 349 ∨ y = 474 ∨ y = 599 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact absurd (by decide : 349 % 3125 ∈ _) hexcl
    · subst hy1
      exact absurd (by decide : 474 % 3125 ∈ _) hexcl
    · subst hy2
      refine ⟨106, ?_⟩
      rw [show (106 : ℕ) = 81 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 599 = 32140)]
      rw [show (81 : ℕ) = 56 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 32140 = 1911)]
      rw [show (56 : ℕ) = 31 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 1911 = 3418)]
      rw [show (31 : ℕ) = 6 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 3418 = 6105)]
      decide
  · -- y % 125 = 109
    have hy : y = 359 ∨ y = 484 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      refine ⟨36, ?_⟩
      rw [show (36 : ℕ) = 11 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 359 = 19330)]
      decide
    · subst hy1
      exact ⟨13, by decide⟩
  · -- y % 125 = 119
    have hy : y = 369 ∨ y = 494 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      refine ⟨74, ?_⟩
      rw [show (74 : ℕ) = 49 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 369 = 19850)]
      rw [show (49 : ℕ) = 24 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 19850 = 35455)]
      decide
    · subst hy1
      exact absurd (by decide : 494 % 3125 ∈ _) hexcl
  · -- y % 125 = 124
    have hy : y = 374 ∨ y = 499 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨13, by decide⟩
    · subst hy1
      refine ⟨108, ?_⟩
      rw [show (108 : ℕ) = 83 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 499 = 26780)]
      rw [show (83 : ℕ) = 58 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 26780 = 47775)]
      rw [show (58 : ℕ) = 33 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 47775 = 2848)]
      rw [show (33 : ℕ) = 8 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 2848 = 5087)]
      decide
