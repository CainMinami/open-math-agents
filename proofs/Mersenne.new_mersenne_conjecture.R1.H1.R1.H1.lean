import OMAReductions.R_Mersenne_new_mersenne_conjecture_R1_H1_R1

-- Step Mersenne.new_mersenne_conjecture.R1.H1.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- At p = 3 all three conditions hold: 3 = 2^1 + 1, mersenne 3 = 7 is prime, and (2^3 + 1) / 3 = 3 is prime.

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R1_H1_R1.H1 := by
  intro p _ _ h
  subst h
  have hs : Mersenne.Nat.IsSpecialForm 3 := ⟨1, Or.inl rfl⟩
  have hw : Mersenne.Nat.GivesWagstaffPrime 3 := ⟨by decide, by norm_num⟩
  have hm : (mersenne 3).Prime := by norm_num [mersenne]
  exact ⟨fun _ => hs, fun _ => hw, fun _ => hm⟩
