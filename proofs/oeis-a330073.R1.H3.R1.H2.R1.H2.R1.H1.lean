import OMAReductions.R_oeis_a330073_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a330073.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H3.R1.H2.R1.H2.R1
-- Credit: @srtsuch

open OMA.S_oeis_a330073

theorem OMA.solution : OMA.R_oeis_a330073_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro y h1 h2 hmod hexcl
  rcases hmod with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
  · -- y % 125 = 18
    have hy : y = 393 ∨ y = 518 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      refine ⟨32, ?_⟩
      rw [show (32 : ℕ) = 7 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 518 = 928)]
      decide
  · -- y % 125 = 23
    have hy : y = 398 ∨ y = 523 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨22, by decide⟩
    · subst hy1
      exact absurd (by decide : 523 % 3125 ∈ _) hexcl
  · -- y % 125 = 28
    have hy : y = 403 ∨ y = 528 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      refine ⟨83, ?_⟩
      rw [show (83 : ℕ) = 58 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 528 = 28360)]
      rw [show (58 : ℕ) = 33 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 28360 = 1689)]
      rw [show (33 : ℕ) = 8 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 1689 = 3023)]
      decide
  · -- y % 125 = 38
    have hy : y = 413 ∨ y = 538 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact absurd (by decide : 413 % 3125 ∈ _) hexcl
    · subst hy1
      exact ⟨15, by decide⟩
  · -- y % 125 = 43
    have hy : y = 418 ∨ y = 543 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨22, by decide⟩
    · subst hy1
      exact absurd (by decide : 543 % 3125 ∈ _) hexcl
  · -- y % 125 = 53
    have hy : y = 303 ∨ y = 428 ∨ y = 553 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact absurd (by decide : 303 % 3125 ∈ _) hexcl
    · subst hy1
      exact absurd (by decide : 428 % 3125 ∈ _) hexcl
    · subst hy2
      exact ⟨13, by decide⟩
  · -- y % 125 = 63
    have hy : y = 313 ∨ y = 438 ∨ y = 563 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨13, by decide⟩
    · subst hy1
      refine ⟨93, ?_⟩
      rw [show (93 : ℕ) = 68 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 438 = 23565)]
      rw [show (68 : ℕ) = 43 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 23565 = 1403)]
      rw [show (43 : ℕ) = 18 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 1403 = 2510)]
      decide
    · subst hy2
      exact absurd (by decide : 563 % 3125 ∈ _) hexcl
  · -- y % 125 = 68
    have hy : y = 318 ∨ y = 443 ∨ y = 568 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨11, by decide⟩
    · subst hy1
      refine ⟨72, ?_⟩
      rw [show (72 : ℕ) = 47 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 443 = 794)]
      rw [show (47 : ℕ) = 22 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 794 = 42550)]
      decide
    · subst hy2
      exact absurd (by decide : 568 % 3125 ∈ _) hexcl
  · -- y % 125 = 73
    have hy : y = 323 ∨ y = 448 ∨ y = 573 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact absurd (by decide : 323 % 3125 ∈ _) hexcl
    · subst hy1
      exact ⟨17, by decide⟩
    · subst hy2
      exact ⟨11, by decide⟩
  · -- y % 125 = 78
    have hy : y = 328 ∨ y = 453 ∨ y = 578 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      exact ⟨11, by decide⟩
    · subst hy2
      exact absurd (by decide : 578 % 3125 ∈ _) hexcl
  · -- y % 125 = 88
    have hy : y = 338 ∨ y = 463 ∨ y = 588 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨11, by decide⟩
    · subst hy1
      exact ⟨17, by decide⟩
    · subst hy2
      refine ⟨28, ?_⟩
      rw [show (28 : ℕ) = 3 + 25 by rfl, Function.iterate_add_apply, (by decide : f^[25] 588 = 1054)]
      decide
  · -- y % 125 = 98
    have hy : y = 348 ∨ y = 473 ∨ y = 598 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨24, by decide⟩
    · subst hy1
      exact ⟨11, by decide⟩
    · subst hy2
      exact absurd (by decide : 598 % 3125 ∈ _) hexcl
  · -- y % 125 = 103
    have hy : y = 353 ∨ y = 478 ∨ y = 603 := by omega
    rcases hy with hy0 | hy1 | hy2
    · subst hy0
      exact ⟨15, by decide⟩
    · subst hy1
      exact ⟨20, by decide⟩
    · subst hy2
      exact ⟨15, by decide⟩
  · -- y % 125 = 113
    have hy : y = 363 ∨ y = 488 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact absurd (by decide : 363 % 3125 ∈ _) hexcl
    · subst hy1
      exact absurd (by decide : 488 % 3125 ∈ _) hexcl
  · -- y % 125 = 118
    have hy : y = 368 ∨ y = 493 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨11, by decide⟩
    · subst hy1
      exact absurd (by decide : 493 % 3125 ∈ _) hexcl
  · -- y % 125 = 123
    have hy : y = 373 ∨ y = 498 := by omega
    rcases hy with hy0 | hy1
    · subst hy0
      exact ⟨22, by decide⟩
    · subst hy1
      exact absurd (by decide : 498 % 3125 ∈ _) hexcl
