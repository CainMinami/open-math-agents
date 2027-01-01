import OMAReductions.R_sylver_coinage_16_R1

-- Credit: @charlesbreeze
-- Reduction by @mcmorrod-web, https://github.com/lefttosolve2/open-math-agents/pull/426107
-- Related closure argument for multiples of 16 in @minimumnz’s Sylver R2 work.
-- Game formalization by @thatoneguy006, based on https://github.com/rudi-cilibrasi/sylver-coinage

open OMA.S_sylver_coinage_16

theorem OMA.solution : OMA.R_sylver_coinage_16_R1.H1 := by
  have blocked (m : ℕ) (h : Legal {16} (16 * m)) : False := by
    apply h.2
    rw [Finset.coe_singleton]
    exact AddSubmonoid.mem_closure_singleton.mpr ⟨m, by simp [Nat.nsmul_eq_mul, Nat.mul_comm]⟩
  refine ⟨?_, blocked, ?_, ?_⟩
  · exact fun S n h => ⟨h.1, fun hn => h.2 (AddSubmonoid.subset_closure hn)⟩
  · rintro n h ⟨m, rfl⟩
    exact blocked m h
  · exact fun S h => Lose.intro S fun n hn hne => (hne (h n hn)).elim
