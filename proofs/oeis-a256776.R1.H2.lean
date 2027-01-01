import OMAReductions.R_oeis_a256776_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A256776
-- Credit: @charlesbreeze for the injectivity by cancellation.
-- The reduction is by @kkvirani. Previous proof in PR #415147.
theorem OMA.solution : OMA.R_oeis_a256776_R1.H2 := by
  intro h
  have hf : Function.Injective (fun m : ℕ => (10*m+1)^2+256) := by
    intro a b he
    have hlin : 10*a+1 = 10*b+1 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (Nat.add_right_cancel he)
    omega
  apply (h.image hf.injOn).mono
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨hm, 10*m+1, rfl⟩
